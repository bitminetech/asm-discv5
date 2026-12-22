import ImportedProofs.Secp256k1Sign.StepChoiceX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def routeTests (kind : Word) (ts : List Choice) :=
  (checks kind ts).flatMap choiceCode

theorem route_effect (s : Cpu) (base : Word) (live : s.ms = none) (safe : ChoiceTargets base)
    {first : Option Choice} {ts : List Choice}
    (ordered : Discv5.Step.Order first ts) (pc : s.rip = base + BitVec.ofNat 64 (choicePC first)) :
    let u := execute (routeTests (s.regs.rax) ts) s
    u.rip = base + BitVec.ofNat 64 (routePC (destination (s.regs.rax) ts)) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  induction ordered generalizing s with
  | nil => exact ⟨pc,rfl,live,rfl,rfl⟩
  | @cons t ts _ ih =>
    obtain ⟨ip,regs,on,df,mem⟩ := choice_effect s base t pc live safe
    unfold routeTests
    rw [checks,destination]
    by_cases same : ¬t.bypass (s.regs.rax) = true
    · rw [if_neg same,if_neg same,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [if_neg same] at ip
      exact ⟨ip,regs,on,df,mem⟩
    rw [if_pos (not_not.mp same),if_pos (not_not.mp same),List.flatMap_cons,execute_append]
    rw [if_pos (not_not.mp same)] at ip
    obtain ⟨last,r,h,v,m⟩ := ih _ on ip
    have tag := congrArg Regs.rax regs
    rw [tag] at last r h v m
    exact ⟨last,r.trans regs,h,v.trans df,m.trans mem⟩

end Discv5.Step.X86_64
