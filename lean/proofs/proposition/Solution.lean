-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.StatisticalMechanics.ParticleProcesses.SwitchedTwistedSSEP

theorem wishpool_solution : wishpool_target_prop := by
  intro L N hL _hN f g
  have answer := D5.S3.StatisticalMechanics.ParticleProcesses.SwitchedTwistedSSEP.result hL f g
  exact ⟨answer.1, answer.2.1⟩
