import ImportedProofs.Secp256k1Decompress.X86_64.SavedFrame

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority returnCode returnSlots)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC maxSteps)

structure Rejected (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  restoredStack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = 5#64
  memory : ∀ p, ¬ (stack s).Contains p → out.mem.read p = s.mem.read p
  live : out.ms = none

private theorem dispatch_data (a : Authority) (s : Cpu) : DataGrants a dispatch s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def RejectedTrace (s : Cpu) (a : Authority) (events : List Crypto.X86_64.Event) : Prop :=
  ∃ t seen, LiftReturned s t ∧ LiftTrace s t a seen ∧ t.regs.get .rax = 5#64 ∧
    events = (seen ++ parentTrace dispatch t) ++ parentTrace leave (execute dispatch t)

set_option maxRecDepth 18000 in
theorem Entry.reject {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) (invalid : liftX (inputTag s) (inputX s) = none) :
    ∃ out events, LinkedReplay (family s.rip) a s events out ∧
      Rejected s out ∧ events.length ≤ maxSteps + 22 ∧ RejectedTrace s a events := by
  obtain ⟨t, firstEvents, first, ret, budget, observation⟩ := h.lift_return authorityScope
  have status : t.regs.get .rax = 5#64 := by
    rcases ret.status with zero | rejected
    · have impossible := ret.value
      rw [invalid, Option.map_none, if_pos zero] at impossible
      contradiction
    · exact rejected
  let code := h.executable .decompress
  let body := execute dispatch t
  have dispatched := dispatch_effect ret.pc ret.live (h.near 0xc1 (by decide))
  have path := dispatch_replay ret.pc ret.live (h.near 0xc1 (by decide))
    (first.keeps_code code (h.code .decompress)) ⟨code.code, code.separate⟩ (dispatch_data a t)
  have prefixRun := first.append path
  have pc : body.rip = s.rip + 0xc1#64 := by
    rw [dispatched.pc, status]
    rfl
  have sp : body.regs.get .rsp = s.regs.get .rsp - 216#64 := by rw [dispatched.regs, ret.stack]
  have saved := h.lift_return_saved ret
  have result := leave_effect s body dispatched.live h.canonicalLink sp
    (by rw [dispatched.memory]; exact h.lift_return_link ret)
    (fun i => by rw [dispatched.memory]; exact saved i)
  have tail := leave_replay pc (prefixRun.keeps_code code (h.code .decompress))
    ⟨code.code, code.separate⟩ (h.leave_data sp dispatched.live) result.live
  refine ⟨execute leave body, (firstEvents ++ parentTrace dispatch t) ++ parentTrace leave body,
    prefixRun.append tail, ⟨result.pc, result.stack, result.registers, ?_, ?_, result.live⟩, ?_, ⟨t, firstEvents, ret, observation, status, rfl⟩⟩
  · rw [result.status, dispatched.regs, status]
  · intro p outside
    rw [result.memory, dispatched.memory]
    exact h.lift_return_outside ret p outside
  · simp only [List.length_append, parent_trace_length]
    change firstEvents.length + 2 + 8 ≤ maxSteps + 22
    omega

end Discv5.Imported.Secp256k1Decompress.X86_64
