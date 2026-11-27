import LeanQueueingTheory.Textbook.Chapter02

/-! Teaching examples that check the support shift and degenerate endpoints. -/
namespace LeanQueueingTheory.Examples.Chapter02

open MeasureTheory ProbabilityTheory
open LeanQueueingTheory.Probability
open scoped NNReal

noncomputable def fair : Geometric.Parameters := ⟨1 / 2, by norm_num, by norm_num⟩
def immediate : Geometric.Parameters := ⟨0, le_rfl, by norm_num⟩

theorem fair_mean_failures : ∫ n : ℕ, (n : ℝ) ∂Geometric.failures fair = 1 := by
  rw [Geometric.mean_failures]
  norm_num [fair]

theorem fair_mean_trials : ∫ n : ℕ, (n : ℝ) ∂Geometric.trials fair = 2 := by
  rw [Geometric.mean_trials]
  norm_num [fair]

theorem immediate_success : (Geometric.trials immediate).real {1} = 1 := by
  simpa [immediate] using Geometric.trials_mass_succ immediate 0

theorem zero_trials_impossible (p : Geometric.Parameters) :
    (Geometric.trials p).real {0} = 0 := Geometric.trials_mass_zero p

/-- Three arrivals per unit time, observed for two units: mean and variance are six. -/
theorem count_mean_and_variance :
    (∫ n : ℕ, (n : ℝ) ∂Poisson.countLaw 3 2) = 6 ∧
      variance (fun n : ℕ => (n : ℝ)) (Poisson.countLaw 3 2) = 6 := by
  rw [Poisson.mean_countLaw, Poisson.variance_countLaw]
  norm_num

theorem zero_duration_variance (rate : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (Poisson.countLaw rate 0) = 0 := by
  rw [Poisson.variance_countLaw]
  simp

def uniformTwoEight : Uniform.Parameters := ⟨2, 8, by norm_num⟩

theorem uniform_mean_variance :
    (∫ x : ℝ, x ∂Uniform.law uniformTwoEight) = 5 ∧
      variance (fun x : ℝ => x) (Uniform.law uniformTwoEight) = 3 := by
  rw [Uniform.mean, Uniform.variance_eq]
  norm_num [uniformTwoEight]

/-- The textbook fixes the overall mean, so each of four stages has rate eight. -/
theorem erlang_four_stages :
    (∫ x : ℝ, x ∂Erlang.law (Erlang.homogeneous 4 2 (by norm_num) (by norm_num))) = 1 / 2 ∧
      variance (fun x : ℝ => x)
        (Erlang.law (Erlang.homogeneous 4 2 (by norm_num) (by norm_num))) = 1 / 16 := by
  rw [Erlang.homogeneous_mean, Erlang.homogeneous_variance]
  norm_num

noncomputable def paretoFiniteMean : Pareto.Parameters := ⟨1, 3 / 2, by norm_num, by norm_num⟩
def paretoInfiniteMean : Pareto.Parameters := ⟨1, 1, by norm_num, by norm_num⟩

/-- A valid probability law may have a finite mean but no finite second moment. -/
theorem pareto_mean_without_second_moment :
    Integrable (fun x : ℝ => x) (Pareto.law paretoFiniteMean) ∧
      (∫ x : ℝ, x ∂Pareto.law paretoFiniteMean) = 3 ∧
      ¬ Integrable (fun x : ℝ => x ^ 2) (Pareto.law paretoFiniteMean) := by
  rw [Pareto.integrable_mean_iff, Pareto.mean _ (by norm_num [paretoFiniteMean]),
    Pareto.integrable_sq_iff]
  norm_num [paretoFiniteMean]

/-- The shape-one boundary still defines a probability measure; its mean is not integrable. -/
theorem pareto_shape_one_nonintegrable :
    ¬ Integrable (fun x : ℝ => x) (Pareto.law paretoInfiniteMean) := by
  rw [Pareto.integrable_mean_iff]
  norm_num [paretoInfiniteMean]

theorem fair_variance_and_tail :
    variance (fun n : ℕ => (n : ℝ)) (Geometric.trials fair) = 2 ∧
      (cond (Geometric.trials fair) (Set.Ioi 3)).real (Set.Ioi 5) = 1 / 4 := by
  constructor
  · rw [Geometric.variance_trials]
    norm_num [fair]
  · rw [show 5 = 3 + 2 from rfl, Geometric.trials_memoryless_tail fair (by norm_num [fair]),
      Geometric.trials_survival]
    norm_num [fair]

/-- Two successes in three fair trials, with the last trial a success. -/
theorem two_successes_in_three_trials : (NegativeBinomial.trials fair 2).real {3} = 1/4 := by
  change (NegativeBinomial.trials fair 2).real {(1 : ℕ)+2} = (1 : ℝ)/4
  rw [NegativeBinomial.trials_mass_shift, NegativeBinomial.failures_mass]
  norm_num [fair]

end LeanQueueingTheory.Examples.Chapter02
