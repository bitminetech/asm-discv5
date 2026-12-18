import ImportedProofs.Discv5OnHandshake.X86_64KeyStack
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.DeriveKeys.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read platformState)
open Crypto.Baseline (Authority)
open MessageDecrypt.X86_64 (noPeer)
open OnHandshake (Pointers KeyResult key_result keyBuffers derivation)
open OnHandshake.X86_64 (AtChild Context key_arguments sitePC resumeSite)
open OnMessagePacket (challengeSlot resumeSP callSP)
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Derived (k : LinkLayout) (base : Address) (l : SendMessage.Layout) (q : Pointers)
    (i : OnHandshake.Input) (j : Nat) (s t : Cpu) (xs : List InstructionObservation) : Prop where
  model : ∃ c : Invocation k, c.cpu = s ∧ inputs c.cpu = derivation i j ∧
    c.Scheduled (noPeer (scope k c.cpu)) 0 xs t
  limit : xs.length ≤ X86_64.limit
  pc : t.rip = sitePC base (resumeSite .derive)
  sp : t.regs.rsp = resumeSP l
  live : t.ms = none
  direction : t.flags.df = false
  context : Context q t
  platform : fixedRegs t = fixedRegs s
  answer : KeyResult l i j (byteView s.mem) (byteView t.mem) t.regs.rax

variable {base : Address} {l : SendMessage.Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {s : Cpu} {a : Authority} {k : LinkLayout} {i : OnHandshake.Input}

theorem derive (v : l.Valid d) (arch : l.isa = .x86_64) (bound : j < 32)
    (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k s a)
    (canonicalPC : canonical (sitePC base (resumeSite .derive)) = true)
    (data : (keyBuffers l j).input (byteView s.mem) = derivation i j) :
    ∃ t xs, Derived k base l q i j s t xs := by
  let c := keyInvocation v bound call work state slot host canonicalPC
  have eq : c.cpu = s := rfl
  have input := key_input call work state slot data
  have args := key_arguments call work state slot
  obtain ⟨t,xs,run,rest⟩ := c.serial
  have proof := requirements_iff.mp _root_.X86_64.discv5_derive_keys.equal k
  obtain ⟨limit,live⟩ := (proof.termination c _ 0).2 _ _ run
  obtain ⟨sp,regs,sys⟩ := proof.abi c _ _ _ _ run
  obtain ⟨code,success⟩ := proof.reference c _ _ _ _ run
  have failure := (proof.disclosure c _ _ _ _ run).1
  rw [eq,input,args] at success failure
  rw [eq,input] at code
  rw [eq] at regs sp sys rest
  have df : t.flags.df = s.flags.df := congrArg (fun z => z.2.2.2.2.2) sys
  refine ⟨t,xs,⟨c,eq,input,run⟩,limit,run.2.trans call.link,?_,live,df.trans call.forward,
    ⟨⟨(regs 5).trans call.args.1.work,(regs 2).trans call.args.1.state,
      (regs 0).trans call.args.1.slot,(regs 1).trans call.args.1.key,
      (regs 4).trans call.args.1.flag⟩,(regs 3).trans call.args.1.sender⟩,sys,
    key_result v bound code success ?_ ?_⟩
  · change t.regs.rsp = s.regs.rsp + 8#64 at sp
    have bytes : l.linkBytes = 8 := by
      simp [SendMessage.Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
    rw [sp,call.sp,callSP,resumeSP,bytes,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  · intro bad p hit
    rw [byteView_read,byteView_read]
    exact failure bad p hit
  · intro p keep away
    rw [byteView_read,byteView_read]
    apply rest
    rintro (used|hit)
    · exact held_outside v arch call.sp keep used
    · rw [args] at hit
      exact away hit

end Discv5.DeriveKeys.X86_64
