import ImportedProofs.Discv5OnHandshake.X86_64PutSetup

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

open SessionFind.X86_64 (Authority)
open SessionPut.X86_64 (copyTarget find_input_read_away)
variable {text : Word → Prop} {ret src dst : Word} {auth : Authority} {j : SessionPut.X86_64.Site}

theorem PutStack.no_link (st : PutStack l s) {a : Word} (h : ¬l.stack.Contains a) :
    ∀ b < 8, a ≠ (findInput s).regs.rsp + BitVec.ofNat 64 b := by
  intro b hb eq
  obtain ⟨_,_,valid,sub,_⟩ := find_stack_bounds st
  subst a
  exact h (sub _ (Bucket.X86_64.offset_in valid hb))

theorem copy_loaded (host : PutHost l ret s auth text) (st : PutStack l s)
    (setup : CopySetup s t src dst j) : Copy.X86_64.ImageLoaded t.rip t.mem := by
  rw [setup.pc,setup.mem]
  apply Eq.trans _ host.images.2.2.2
  unfold Copy.X86_64.memoryImage
  apply List.map_congr_left
  intro b hb
  have h := (host.separate _ (host.copy_at b (List.mem_range.mp hb))).1
  apply congrArg UInt8.ofBitVec
  rw [Mem.writeSize,Bucket.X86_64.writeN_outside]
  · exact find_input_read_away s _ (st.spill _ h)
  · exact st.no_link h

theorem put_copy (v : l.Valid d) (host : PutHost l ret s auth text) (st : PutStack l s)
    (live : s.ms = none) (df : s.flags.df = false) (setup : CopySetup s t src dst j)
    (hj : j ∈ [33,37]) (input : Within ⟨src,32⟩ l.scratch)
    (output : Within ⟨dst,32⟩ l.stateArea) :
    Copy.X86_64.Entry (putGrants auth) t := by
  have code : Copy.X86_64.code t = copyText s := by rw [Copy.X86_64.code,setup.pc]; rfl
  have source : Copy.X86_64.source t = ⟨src,32⟩ := by
    rw [Copy.X86_64.source,setup.srcAt,setup.count]; rfl
  have dest : Copy.X86_64.destination t = ⟨dst,32⟩ := by
    rw [Copy.X86_64.destination,setup.dstAt,setup.count]; rfl
  have stack : Copy.X86_64.stack t = SessionFind.X86_64.returnSlot (findInput s) := by
    rw [Copy.X86_64.stack,setup.rsp]; rfl
  obtain ⟨_,align,valid,inside,_⟩ := find_stack_bounds st
  refine ⟨copy_loaded host st setup,setup.live.trans live,setup.clear.trans df,
    by rw [code]; exact host.copyValid,by rw [source]; exact input.1,by rw [dest]; exact output.1,
    by rw [stack]; exact valid,?_,?_,?_,by rw [setup.rsp]; exact align,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [source,dest]
    exact fun a r w => v.stateScratch _ ⟨output.2 _ w,input.2 _ r⟩
  · rw [code,dest]
    exact fun a r w => (host.separate _ (host.copies _ r)).2 (output.2 _ w)
  · rw [stack,dest]
    exact fun a r w => v.stackState _ ⟨inside a r,output.2 _ w⟩
  · rw [setup.ret]
    exact host.loop.executable j
  · rw [setup.ret,code]
    exact (host.copyReturn j hj).1
  · rw [setup.ret]
    exact (host.copyReturn j hj).2
  · rw [code]
    exact fun a h => host.executable a (host.copies a h)
  · rw [source]
    exact fun a h => (host.find.read a (.inr (.inr (.inl (input.2 _ h))))).1
  · rw [stack]
    exact fun a h => (host.find.read a (.inl (inside a h))).1
  · rw [dest]
    exact fun a h => host.write a (output.2 a h)

end Discv5.OnHandshake.X86_64
