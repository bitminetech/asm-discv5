import ImportedProofs.Discv5OnHandshake.X86_64PutLookup

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionFind.X86_64 (context slotAddress table returnSlot)
open SendMessage.X86_64 (FindHost)

theorem find_stack_bounds (st : PutStack l s) :
    64 ≤ (findInput s).regs.rsp.toNat ∧ (findInput s).regs.rsp.toNat % 16 = 8 ∧
    (returnSlot (findInput s)).Valid ∧
    (∀ a, (returnSlot (findInput s)).Contains a → l.stack.Contains a) ∧
    (SessionFind.X86_64.stack (findInput s)).Disjoint (returnSlot (findInput s)) := by
  have sp : (findInput s).regs.rsp = s.regs.rsp - 64#64 := (find_input_registers s).1
  have lower := st.lower
  have upper := st.upper
  have align := st.align
  have mid : (s.regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.regs.rsp.toNat; omega)]; rfl
  have bottom : (s.regs.rsp - 128#64).toNat = s.regs.rsp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by change 128 ≤ s.regs.rsp.toNat; omega)]; rfl
  have low : (findInput s).regs.rsp - 64#64 = s.regs.rsp - 128#64 := by
    rw [sp,BitVec.sub_sub]; rfl
  refine ⟨by rw [sp]; omega,by rw [sp]; omega,?_,?_,?_⟩
  · simp only [returnSlot,Baseline.Region.Valid,sp]
    omega
  · intro a h
    apply st.own
    simp only [returnSlot,privateStack,Baseline.Region.Contains,sp] at h ⊢
    omega
  · intro a h bad
    simp only [SessionFind.X86_64.stack,Baseline.Region.Contains,low] at h
    simp only [returnSlot,Baseline.Region.Contains,sp] at bad
    omega

theorem put_find {code : Word → Prop} {auth : SessionFind.X86_64.Authority}
    (v : l.Valid d) (arch : l.isa = .x86_64) (call : AtChild base l q .put s)
    (args : PutArgs l s) (data : Cache l i (byteView s.mem))
    (host : FindHost l code auth (findInput s))
    (sep : ∀ a, code a → ¬l.stack.Contains a) :
    SessionFind.X86_64.Entry auth (findInput s) := by
  have st := put_stack_bounds v arch call
  have layout := lookup_data v st args data
  obtain ⟨ctx,id,ep,tab⟩ := layout.regions v
  obtain ⟨room,nv,ev,bound⟩ := layout.bounds v
  obtain ⟨low,align,valid,ret,apart⟩ := find_stack_bounds st
  refine ⟨call.live,host.callerImage,host.calleeImage,host.callerCodeValid,host.calleeCodeValid,
    host.calleeBelow,host.separateCode,low,align,?_,valid,room,nv,ev,bound,host.callerExecutable,
    host.calleeExecutable,?_,?_,?_,?_,?_,?_,?_,?_,host.returnCanonical,host.returnExecutable,
    host.returnSeparate⟩
  · exact (find_input_registers s).2.2.2.2.2.2.2.2.2.trans call.forward
  · exact fun a h => host.read a (.inr (.inr (.inl (ctx a h))))
  · exact fun a h => host.read a (.inr (.inr (.inl (id a h))))
  · exact fun a h => host.read a (.inr (.inr (.inl (ep a h))))
  · exact fun a h => host.read a (.inr (.inl (tab a h)))
  · exact fun a h => host.read a (.inl (st.nested a h))
  · exact fun a h => host.write a (st.nested a h)
  · exact fun a h => host.read a (.inl (ret a h))
  · intro a hit
    have inside := st.nested a hit
    exact ⟨fun h => sep a (host.image _ (.inl h)) inside,
      fun h => sep a (host.image _ (.inr h)) inside,
      fun h => v.stackScratch _ ⟨inside,ctx _ h⟩,fun h => v.stackScratch _ ⟨inside,id _ h⟩,
      fun h => v.stackState _ ⟨inside,tab _ h⟩,apart a hit,fun h => v.stackScratch _ ⟨inside,ep _ h⟩⟩

end Discv5.OnHandshake.X86_64
