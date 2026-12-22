import ImportedProofs.Discv5ReseedRISCV64.UserSHACall
import ImportedProofs.Secp256k1Sign.WhoUserProfileRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Discv5.Reseed.RISCV64
open LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure Backed (layout : TranslatedMemory) (entered : RegisterMachine) (start : CPU) : Prop where
  identity : ∀ a, layout.backing a = a
  observed : ∀ a, layout.observed a → a.toNat < 0x1000000 ∧ entered.mem[a.toNat]?.isSome
  execute : ∀ a, (start.mem.perm a).x = true → layout.observed a
  load : ∀ a, (start.mem.perm a).r = true → layout.observed a
  write : ∀ a, (start.mem.perm a).w = true → layout.observed a ∧ layout.owned a

variable {layout : TranslatedMemory} {entered m : RegisterMachine} {start s : CPU}
    {ordinary : Addr → Prop} {a : Addr} {n : Nat}

theorem Backed.span (map : Backed layout entered start)
    (pos : 0 < n) (size : n ≤ 8)
    (h : ∀ i < n, layout.observed (a + BitVec.ofNat 64 i)) : Within a n := by
  have first := (map.observed _ (h 0 pos)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  have last := (map.observed _ (h (n-1) (by omega))).1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at last
  exact ⟨pos,by omega⟩

theorem Backed.readAt {x : MemoryAccessType mem_payload}
    (map : Backed layout entered start) (b : Board m) (frame : RAMFrame ordinary entered m)
    (state : VirtualState layout m s)
    (pos : 0 < n) (size : n ≤ 8) (align : a.toNat % n = 0) (access : Scalar x)
    (h : ∀ i < n, layout.observed (a + BitVec.ofNat 64 i)) :
    VirtualRead layout m s.mem a n x := by
  refine ⟨?_,h,fun i _ => by rw [map.identity, map.identity]⟩
  rw [map.identity]
  apply read b (map.span pos size h) align access
  intro j hj
  have view := state.ram _ (h j hj)
  rw [map.identity] at view
  have present := frame.present _ (map.observed _ (h j hj)).2
  change _ = some (s.mem.read8 _)
  rw [← view]
  cases cell : m.mem[(a + BitVec.ofNat 64 j).toNat]? with
  | none => rw [cell] at present; contradiction
  | some _ => rfl

theorem Backed.fetch (map : Backed layout entered start) (b : Board m)
    (frame : RAMFrame ordinary entered m) (state : VirtualState layout m s)
    (permissions : SamePermission start s) : FetchAuthority layout m s := by
  intro a n width align can
  apply map.readAt b frame state (by omega) (by omega) align (.inr (.inr rfl))
  intro i hi
  apply map.execute
  rw [permissions]
  exact (allPerm_true_iff s.mem (·.x) a n).mp can i hi

theorem Backed.data (map : Backed layout entered start) (b : Board m)
    (frame : RAMFrame ordinary entered m) (state : VirtualState layout m s)
    (permissions : SamePermission start s) : VirtualData layout m s := by
  refine ⟨profile b, ?_, ?_⟩
  · intro x delta w h
    refine ⟨operand b state.regs _ _ _ _ (.inl rfl),?_⟩
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at h
    apply map.readAt b frame state (by cases w <;> decide) (by cases w <;> decide)
      h.1 (.inl rfl)
    intro i hi
    apply map.load
    rw [permissions]
    exact (allPerm_true_iff s.mem (·.r) _ _).mp (Bool.and_eq_true_iff.mp h.2).1 i hi
  · intro x delta w h
    refine ⟨operand b state.regs _ _ _ _ (.inr rfl),?_⟩
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at h
    let q := s.reg x + delta.signExtend 64
    have rights (i) (hi : i < w.bytes) :
        layout.observed (q + BitVec.ofNat 64 i) ∧ layout.owned (q + BitVec.ofNat 64 i) := by
      apply map.write
      rw [permissions]
      exact (Bool.and_eq_true_iff.mp ((allPerm_true_iff s.mem (fun p => p.w && !p.x) _ _).mp h.2 i hi)).1
    have range := map.span (a := q) (n := w.bytes) (by cases w <;> decide)
      (by cases w <;> decide) (fun i hi => (rights i hi).1)
    rw [map.identity]
    refine ⟨?_,fun i hi => (rights i hi).1, fun i hi => (rights i hi).2,
      fun _ _ => map.identity _,fun _ _ _ _ eq => (map.identity _).symm.trans eq⟩
    cases w
    · exact byteWrite b range
    · exact UserRAM.write b range h.1
    · exact UserRAM.write b range h.1

end Discv5.RISCV64.UserRAM
