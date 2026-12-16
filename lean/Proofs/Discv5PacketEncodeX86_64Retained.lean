import Proofs.Discv5PacketEncodeX86_64Saved

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (spillAddress spillRegister continuation)
open Discv5.Bucket.X86_64 (writeN_outside)

set_option maxRecDepth 28000
set_option maxHeartbeats 2400000

def OffSizes (sp addr : Val) : Prop :=
  ∀ off : Val, off = 2344#64 ∨ off = 2352#64 → ∀ j < 8, addr ≠ sp + off + BitVec.ofNat 64 j

structure Kept (s t : Cpu) : Prop where
  ptr : t.regs.rsp = s.regs.rsp
  same : ∀ addr, OffSizes s.regs.rsp addr → t.mem.read addr = s.mem.read addr

theorem Kept.of_mem {s t : Cpu} (ptr : t.regs.rsp = s.regs.rsp) (mem : t.mem = s.mem) : Kept s t :=
  ⟨ptr,fun _ _ => by rw [mem]⟩

theorem Kept.trans {s t u : Cpu} (a : Kept s t) (b : Kept t u) : Kept s u := by
  refine ⟨b.ptr.trans a.ptr,?_⟩
  intro addr other
  exact (b.same addr (a.ptr.symm ▸ other)).trans (a.same addr other)

theorem sizing_frame (base : Val) (s : Cpu) (message cap : Val) :
    Kept s (sizingState base s message cap) := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  have ka : Kept s a := by
    refine ⟨rfl,?_⟩
    intro addr off
    exact writeN_outside s.mem _ _ (headerSize s) 8 (off 2344#64 (.inl rfl))
  obtain ⟨_,_,_,ptr,mem⟩ := total_result a message
  have kb : Kept s b := ka.trans (.of_mem ptr mem)
  have kc : Kept s c := by
    apply kb.trans
    refine ⟨rfl,?_⟩
    intro addr off
    exact writeN_outside b.mem _ _ b.regs.rcx 8 (off 2352#64 (.inr rfl))
  unfold sizingState
  split
  · exact kc
  · obtain ⟨_,_,_,sp,keep⟩ := capacity_result base c cap
    exact kc.trans (.of_mem sp keep)

theorem preflight_frame (base : Val) (s : Cpu) (n message cap : Val) :
    Kept s (preflightState base s n message cap) := by
  obtain ⟨mem,sp,_⟩ := auth_preserves base s n
  have a := Kept.of_mem sp mem
  unfold preflightState
  cases authWord s.regs.r15 n with
  | none => exact a
  | some len => exact a.trans (sizing_frame base _ message cap)

theorem retained_slot {initial : Cpu} {targets : Children} {calls : CallWords}
    (entry : SaveEntry targets calls initial) (fits : initial.regs.rsp.toNat + 8 ≤ 2^64)
    (i j : Nat) (fit : i ≤ 6) (byte : j < 8) :
    OffSizes (stack initial).base (spillAddress initial i + BitVec.ofNat 64 j) := by
  intro off which k hk eq
  have bound := entry.stackLower
  have frame : (stack initial).base.toNat = initial.regs.rsp.toNat - 2424 := BitVec.toNat_sub_of_le bound
  have right : off.toNat = 2344 ∨ off.toNat = 2352 := by
    rcases which with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have same := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_add,slot_nat entry (by omega),frame,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat] at same
  omega

theorem saved_at_exit {initial t : Cpu} {targets : Children} {calls : CallWords}
    (entry : SaveEntry targets calls initial) (fits : initial.regs.rsp.toNat + 8 ≤ 2^64)
    (keep : Kept (frameState initial) t) :
    t.regs.rsp = (stack initial).base ∧
    (∀ i < 6, t.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i)) ∧
    t.mem.readSize .q initial.regs.rsp = continuation initial := by
  have sp := (setup_cursor initial).2.1
  refine ⟨keep.ptr.trans sp,saved_after entry ?_ ?_ fits⟩
  · intro i hi j hj
    apply keep.same
    rw [sp]
    exact retained_slot entry fits _ _ (by omega) hj
  · intro j hj
    apply keep.same
    rw [sp]
    have outside := retained_slot entry fits 0 j (by omega) hj
    simpa [spillAddress] using outside

end Discv5.PacketEncode.X86_64
