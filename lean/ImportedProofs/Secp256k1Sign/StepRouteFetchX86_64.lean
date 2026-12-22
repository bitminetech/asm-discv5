import ImportedProofs.Secp256k1Sign.StepSelectPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

theorem issue_fragment (l : LinkLayout) {base : Word} {s : Cpu} (pc : s.rip = base+616) :
    Fragment l base s issue :=
  .atOffset 616 _ ((dispatch_decoded l).slice 0 _ _ rfl) (by decide +kernel) pc

theorem route_fragment (l : LinkLayout) (s : Cpu) (base : Word) (live : s.ms = none)
    (safe : ChoiceTargets base) {first : Option Choice} {ts : List Choice}
    (order : Discv5.Step.Order first ts) (pc : s.rip = base + BitVec.ofNat 64 (choicePC first)) :
    Fragment l base s (routeTests s.regs.rax ts) := by
  induction order generalizing s with
  | nil => exact .empty
  | @cons t ts _ ih =>
    have hit : Matches l (located (choicePC (some t)) (choiceCode t)) := by
      cases t
      · exact (dispatch_decoded l).slice 5 _ _ rfl
      · exact (dispatch_decoded l).slice 8 _ _ rfl
      · exact (dispatch_decoded l).slice 11 _ _ rfl
      · exact (dispatch_decoded l).slice 15 _ _ rfl
    have f := Fragment.atOffset (base := base) _ _ hit (by cases t <;> decide +kernel) pc
    obtain ⟨ip,regs,on,_⟩ := choice_effect s base t pc live safe
    unfold routeTests
    rw [checks]
    split
    next miss =>
      rw [if_pos miss] at ip
      have h := ih _ on ip
      unfold routeTests at h
      rw [regs] at h
      rw [List.flatMap_cons]
      exact f.append h
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using f

end Discv5.Step.X86_64
