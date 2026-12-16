import ImportedProofs.Discv5SendMessage.Routed

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {r m n t : Memory} {code : Address → Prop}

/-- The local save area includes the x86 argument spills and scratch
    slot. It excludes the caller-owned continuation word at entry. -/
def localArea (l : Layout) : Region := ⟨l.sp-BitVec.ofNat 64 l.own,l.own⟩

theorem local_stack (v : l.Valid i) : Within (localArea l) l.stack := by
  have adj := (Layout.adjustment l).1
  have lo := v.stackRoom
  have hi := v.stackTop
  have base : (localArea l).base.toNat = l.sp.toNat-l.own := Layout.stack_start v (by omega)
  have low : l.stack.base.toNat = l.sp.toNat-l.depth := Layout.stack_start v (Nat.le_refl _)
  have own : (localArea l).bytes = l.own := rfl
  have bytes : l.stack.bytes = l.depth+l.linkBytes := rfl
  constructor
  · unfold Region.Valid
    omega
  · intro a inside
    unfold Region.Contains at *
    omega

theorem after_saves (v : l.Valid i) (input : Inputs r l i)
    (step : Changes (scope l code).protected r m (localArea l).Contains) :
    DataSame l r m ∧ m.read64 (l.scratch.base+8) = l.state := by
  have same := stack_keeps v (step.widen (local_stack v).2)
  have room := v.room
  exact ⟨same,(same.scratch.word 8 (by omega)).trans input.state⟩

theorem flag_outside (v : l.Valid i) (sep : CodeSeparate l code) :
    ∀ z < 8, ¬code (l.scratch.base+1200+32+BitVec.ofNat 64 z) := by
  intro z hz h
  apply (sep.text _ h).2
  change l.scratch.Contains (l.header.base+32+BitVec.ofNat 64 z)
  rw [flag_addr]
  have room := v.room
  have sub := offset_within (off := 1232) (n := 8) v.scratch.1 (by omega) (by decide)
  exact sub.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 z hz)

structure Opening (l : Layout) (i : Input) (code : Address → Prop) (r m n : Memory) : Prop where
  write : ScratchOnly l r n 1232 8
  zero : n.read64 (l.header.base+32) = 0
  random : Generator n l i i.start
  kept : Preserved l code m n

theorem open_flag (v : l.Valid i) (sep : CodeSeparate l code) (input : Inputs r l i)
    (same : DataSame l r m) (run : WordEffect (scope l code).protected m n (l.header.base+32) 0) :
    Opening l i code r m n := by
  obtain ⟨field,keep⟩ := flag_write v sep run
  have effect := field.extend same (DataSame.refl v n)
  exact ⟨effect,run.valueAt,generator_preserved v input.random effect.state,keep⟩

theorem Opening.source (v : l.Valid i) (input : Inputs r l i) (start : Opening l i code r m n)
    (iv : DrawEffect l i code n t .iv i.start) :
    PacketEncode.Bytes t l.sourceId.base i.localId.toList :=
  source_ready v input start.write iv

end Discv5.SendMessage
