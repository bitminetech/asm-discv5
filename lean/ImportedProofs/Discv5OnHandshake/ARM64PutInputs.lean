import ImportedProofs.Discv5OnHandshake.SlotWindows
import ImportedProofs.Discv5OnHandshake.ARM64PutFind

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedARM64
open Arm64 (State)
open Bucket.ARM64 (stack)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

def OutsideStack (base : Word) (s : State) (a : Word) :=
  ¬Zero.ARM64.Within (Bucket.ARM64.stack s).base 96 a ∧
    ¬(SessionFind.ARM64.stack (findEntryProxy base s)).Contains a

theorem PutStack.outside (st : PutStack l base s) {a : Word} (h : ¬l.stack.Contains a) :
    OutsideStack base s a :=
  ⟨fun bad => h (st.saved _ bad),fun bad => h (st.nested _ bad)⟩

theorem put_inputs (v : l.Valid d) (st : PutStack l base s) (args : PutArgs l s)
    (slot : SlotWindows l (selectedAtEntry s)) : InputSafety base s := by
  have area := put_areas v
  have avoid (a : Word) (h : l.scratch.Contains a) : OutsideStack base s a :=
    st.outside (fun bad => v.stackScratch _ ⟨bad,h⟩)
  have safe (a : Word) (h : l.scratch.Contains a) :=
    And.intro (avoid a h).1 (And.intro (avoid a h).2
      (show ¬Copy.ARM64.Within (selectedAtEntry s) 64 a from
        fun bad => v.stateScratch a ⟨window_hit slot.prefixArea bad,h⟩))
  have away (a : Word) (h : l.scratch.Contains a) (off : Nat)
      (lo : 64 ≤ off) (hi : off ≤ 104) :
      ¬Zero.ARM64.Within (selectedAtEntry s + BitVec.ofNat 64 off) 8 a :=
    fun bad => v.stateScratch _ ⟨window_hit (slot.tail off lo hi).1 bad,h⟩
  constructor
  · rw [args.id]
    exact fun j hj => avoid _ (put_inside area.id j hj)
  · rw [args.ep]
    exact fun j hj => avoid _ (put_inside area.endpoint j hj)
  · rw [args.write]
    exact fun j hj => safe _ (put_inside area.write j hj)
  · rw [args.read]
    exact fun j hj => safe _ (put_inside area.read j hj)
  · rw [args.work]
    exact fun j hj => safe _ (put_inside area.clock j hj)
  · rw [args.read]
    intro j hj k hk off mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exact away _ (put_inside_add area.read (8*j) k (by change 8*j+k < 16; omega)) off
      (by omega) (by omega)
  · rw [args.work]
    intro j hj off mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exact away _ (put_inside area.clock j hj) off (by omega) (by omega)

theorem saved_hit (s : State) (j k : Nat) (hj : j < 12) (hk : k < 8) :
    Zero.ARM64.Within (Bucket.ARM64.stack s).base 96
      ((Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) :=
  ⟨8*j+k,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem put_abi (v : l.Valid d) (st : PutStack l base s)
    (slot : SlotWindows l (selectedAtEntry s)) : ABISafety base s := by
  refine ⟨fun j hj k hk => st.apart _ (saved_hit s j k hj hk),
    fun j hj k hk bad => v.stackState _ ⟨st.saved _ (saved_hit s j k hj hk),
      window_hit slot.prefixArea bad⟩,?_⟩
  intro j hj k hk off mem bad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact v.stackState _ ⟨st.saved _ (saved_hit s j k hj hk),
    window_hit (slot.tail off (by omega) (by omega)).1 bad⟩

end Discv5.OnHandshake.ARM64
