import ImportedProofs.Discv5OnHandshake.ARM64KeyStack
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.DeriveKeys.ARM64
open Arm64 (Memory State)
open Crypto.ARM64.Imported
open Hash.ARM64 (stationary)
open OnHandshake (Pointers KeyResult key_result keyBuffers derivation)
open OnHandshake.ARM64 (AtChild Context key_arguments sitePC resumeSite)
open OnMessagePacket (challengeSlot resumeSP resume_call)
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Derived (k : LinkLayout) (base : Address) (l : SendMessage.Layout) (q : Pointers)
    (i : OnHandshake.Input) (j : Nat) (s t : State) (xs : List InstructionObservation) : Prop where
  native : Returned k s t xs
  model : ∃ (c : Invocation k) (m : Memory) (out : State), c.cpu = s.setMem m ∧
    inputs c.cpu = derivation i j ∧ c.Scheduled (stationary (scope k c.cpu)) 0 xs out
  limit : xs.length ≤ ARM64.limit
  pc : t.pc = sitePC base (resumeSite .derive)
  sp : t.sp = resumeSP l
  context : Context q t
  platform : fixedRegs t = fixedRegs s
  answer : KeyResult l i j s.mem t.mem (t.readReg64 .x0)

variable {base : Address} {l : SendMessage.Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {s : State} {m : Memory} {k : LinkLayout} {i : OnHandshake.Input}

theorem derive (v : l.Valid d) (arch : l.isa = .arm64) (bound : j < 32)
    (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k s m)
    (data : (keyBuffers l j).input s.mem = derivation i j) :
    ∃ t xs, Derived k base l q i j s t xs := by
  let c := keyInvocation v bound call work state slot host
  have eq : c.cpu = s.setMem m := rfl
  have input := key_input v bound call work state slot host data
  have args := key_arguments call work state slot
  have physical : inputs s = derivation i j := by rw [inputs,args,data]
  obtain ⟨t,xs,out,run,res⟩ := from_model c eq host
  have proof := requirements_iff.mp _root_.ARM64.discv5_derive_keys.equal k
  have limit := ((proof.termination c _ 0).2 _ _ run).1
  have sys := res.platform
  have regs := res.registers
  refine ⟨t,xs,res,⟨c,m,out,eq,input,run⟩,limit,res.pc.trans call.link,
    res.stack.trans (call.sp.trans (resume_call (l := l) (by rw [arch]; decide)).1.symm),
    ⟨⟨(regs 11).trans call.args.1.work,(regs 4).trans call.args.1.state,
      (regs 2).trans call.args.1.slot,(regs 3).trans call.args.1.key,
      (regs 6).trans call.args.1.flag⟩,(regs 5).trans call.args.1.sender⟩,
    Prod.ext sys.vectors (Prod.ext sys.fpsr (Prod.ext sys.threadPointer (sys.regs 18 rfl))),
    key_result v bound ?_ ?_ ?_ ?_⟩
  · rw [res.code,physical]
  · have h := res.success
    rw [physical,args] at h
    exact h
  · have h := res.failure
    rw [physical,args] at h
    exact h
  · intro p keep away
    apply read8_of_cell
    apply res.frame
    rintro (used|hit)
    · exact held_outside v call.sp keep used
    · rw [args] at hit
      exact away hit

end Discv5.DeriveKeys.ARM64
