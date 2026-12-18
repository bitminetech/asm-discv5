import ImportedProofs.Discv5OnHandshake.SlotWindows
import ImportedProofs.Discv5OnHandshake.X86_64PutFind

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

theorem key_source (area : PutAreas l) (args : PutArgs l s)
    (src : Word) (h : src ∈ [s.regs.rcx,s.regs.rcx+8#64,s.regs.r8,s.regs.r8+8#64])
    (j : Nat) (hj : j < 8) : l.scratch.Contains (src + BitVec.ofNat 64 j) := by
  rw [args.write,args.read] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact put_inside area.write j (by change j < 16; omega)
  · exact put_inside_add area.write 8 j (by change 8+j < 16; omega)
  · exact put_inside area.read j (by change j < 16; omega)
  · exact put_inside_add area.read 8 j (by change 8+j < 16; omega)

theorem put_caller (v : l.Valid d) (st : PutStack l s) (args : PutArgs l s)
    (slot : SlotWindows l (selectedAddress s)) : CallerRegions s := by
  have area := put_areas v
  have avoid (a : Word) (h : l.scratch.Contains a) : ¬(privateStack s).Contains a :=
    fun bad => v.stackScratch _ ⟨st.own a bad,h⟩
  have apart (a : Word) (h : l.scratch.Contains a) : ¬(outputSlot s).Contains a :=
    fun bad => v.stateScratch _ ⟨slot.full.2 a bad,h⟩
  refine ⟨fun a h bad => v.stackState _ ⟨st.own _ h,slot.full.2 a bad⟩,?_,?_,?_,?_,?_,
    fun src h j hj => avoid _ (key_source area args src h j hj),
    fun src h j hj => apart _ (key_source area args src h j hj)⟩
  · rw [args.id]
    exact fun j hj => avoid _ (put_inside area.id j hj)
  · rw [args.ep]
    exact fun j hj => avoid _ (put_inside area.endpoint j hj)
  · rw [args.ep]
    exact fun j hj => apart _ (put_inside area.endpoint j hj)
  · rw [args.work]
    exact fun j hj => avoid _ (put_inside area.clock j hj)
  · rw [args.work]
    exact fun j hj => apart _ (put_inside area.clock j hj)

end Discv5.OnHandshake.X86_64
