import ImportedProofs.Discv5ReseedRISCV64.NativeOutput

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem NativeLocalPath.deterministic {s t u : RegisterMachine} {code : List instruction}
    (left : NativeLocalPath s code t) (right : NativeLocalPath s code u) : t = u := by
  induction left generalizing u with
  | nil =>
    cases right
    rfl
  | cons step tail ih =>
    cases right with
    | cons next suffix =>
      have same := (EStateM.Result.ok.inj (step.symm.trans next)).2
      cases same
      exact ih suffix

theorem ReseedRun.deterministic {which : LinkedImage} {base : Addr} {m a b : RegisterMachine}
    (left : ReseedRun which base m a) (right : ReseedRun which base m b) : a = b := by
  cases left with
  | intro p q r u v w events prefix1 copyJump1 copy1 _ resume1 shaJump1 sha1 restore1 =>
    cases right with
    | intro p' q' r' u' v' w' events' prefix2 copyJump2 copy2 _ resume2 shaJump2 sha2 restore2 =>
      have samePrefix := NativeLocalPath.deterministic prefix1 prefix2
      subst p'
      have sameCopyEntry := (EStateM.Result.ok.inj (copyJump1.symm.trans copyJump2)).2
      subst q'
      obtain ⟨sameCopy,_⟩ := Discv5.Copy.RISCV64.retires_first_unique copy1.retires copy2.retires
        copy1.returns copy2.returns copy1.first copy2.first
      subst r'
      have sameResume := NativeLocalPath.deterministic resume1 resume2
      subst u'
      have sameSHAEntry := (EStateM.Result.ok.inj (shaJump1.symm.trans shaJump2)).2
      subst v'
      have sameSHA := (EStateM.Result.ok.inj (sha1.symm.trans sha2)).2
      subst w'
      exact NativeLocalPath.deterministic restore1 restore2

end Discv5.Reseed.RISCV64
