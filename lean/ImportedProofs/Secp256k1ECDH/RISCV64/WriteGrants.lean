import ImportedProofs.Secp256k1ECDH.RISCV64.WriteCode

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Width)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants scalar)
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_write8)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def StoreGrants (s : CPU) : Prop :=
  ∀ j : Nat, j < 33 → (Access.write (s.reg 18 + BitVec.ofNat 64 j) .byte).permitted s.mem = true

private theorem keep_store {s : CPU} (op : Op) (reg : (op.step s).reg 18 = s.reg 18)
    (w : StoreGrants s) : StoreGrants (op.step s) := by
  intro j hj
  have ok := w j hj
  simp only [reg, Access.permitted, Arm64.Memory.canWrite,
    allPerm_eq_of_perm (op.permissions s)] at *
  exact ok

private theorem store_grants (items : List (Reg × Nat × Nat)) (s : CPU)
    (fits : items.all (fun x => decide (x.2.2 < 33)) = true) (w : StoreGrants s) :
    DataGrants (storeOps items ++ [scalar (.addi 10 0 0) 2]) s := by
  induction items generalizing s with
  | nil => exact ⟨rfl, trivial⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at fits
    let shift := scalar (.srli 31 x.1 (BitVec.ofNat 6 x.2.1)) 4
    let store := scalar (.store .byte 31 18 (BitVec.ofNat 64 x.2.2)) 4
    have a := keep_store shift (s := s) (by
      change ((s.advance 4).put 31 (s.reg x.1 >>> BitVec.ofNat 6 x.2.1)).reg 18 = _
      simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]) w
    have b := keep_store store (s := shift.step s) rfl a
    refine ⟨rfl, ?_, ih _ fits.2 b⟩
    change ((Access.write ((shift.step s).reg 18 + BitVec.ofNat 64 x.2.2) .byte).permitted
      (shift.step s).mem && true) = true
    rw [a _ fits.1]; rfl

theorem tail_grants (s : CPU) (w : StoreGrants s)
    (read : ∀ i : Nat, i < 4 →
      (Access.read (s.reg 2 + BitVec.ofNat 64 (224 + 8 * i)) .double).permitted s.mem = true) :
    DataGrants afterTag s := by
  let start := scalar (.store .byte 5 18 0) 4
  let load (r : Reg) (k : Addr) := scalar (.load .double r 2 k) 2
  have fixed (v : CPU) (r k j) (nz : j ≠ (0 : Reg)) (neq : j ≠ r) :
      ((load r k).step v).reg j = v.reg j := by
    change ((v.advance 2).put r (v.mem.read64 (v.reg 2 + k))).reg j = _
    rw [Crypto.RISCV64.reg_put, if_neg nz, if_neg neq, Crypto.RISCV64.reg_advance]
  let tagged := start.step s
  have stored : ((start.accesses s).drop 1).all (Access.permitted s.mem) = true := by
    have ok := w 0 (by decide)
    change ((Access.write (s.reg 18 + BitVec.ofNat 64 0) .byte).permitted s.mem && true) = true
    rw [ok]; rfl
  have kept i (hi : i < 4) : (Access.read (tagged.reg 2 + BitVec.ofNat 64 (224 + 8 * i))
      .double).permitted tagged.mem = true := by
    have ok := read i hi
    simp only [Access.permitted, Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, canRead_write8 _ _ _ _ _ ok.2⟩
  have w1 := keep_store start (s := s) rfl w
  have w2 := keep_store (load 14 224) (fixed _ _ _ _ (by decide) (by decide)) w1
  have w3 := keep_store (load 15 232) (fixed _ _ _ _ (by decide) (by decide)) w2
  have w4 := keep_store (load 16 240) (fixed _ _ _ _ (by decide) (by decide)) w3
  have w5 := keep_store (load 17 248) (fixed _ _ _ _ (by decide) (by decide)) w4
  have grant (i : Nat) (hi : i < 4) (v : CPU) (same : v.reg 2 = tagged.reg 2) (mem : v.mem = tagged.mem) :
      ((Access.read (v.reg 2 + BitVec.ofNat 64 (224 + 8 * i)) .double).permitted
        v.mem && true) = true := by rw [same, mem, kept _ hi]; rfl
  let t1 := (load 14 224).step tagged
  let t2 := (load 15 232).step t1
  let t3 := (load 16 240).step t2
  have a := fixed tagged 14 224 2 (by decide) (by decide)
  have b := (fixed t1 15 232 2 (by decide) (by decide)).trans a
  have c := (fixed t2 16 240 2 (by decide) (by decide)).trans b
  exact ⟨stored, grant 0 (by decide) tagged rfl rfl, grant 1 (by decide) t1 a rfl,
    grant 2 (by decide) t2 b rfl, grant 3 (by decide) t3 c rfl,
    store_grants storeList _ (by decide +kernel) w5⟩

theorem ReadyToPublish.grants {s u t : CPU} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) (path : Progress s t) :
    DataGrants beforeTag t ∧ DataGrants afterTag (afterSite t) := by
  have read := path.readable h.stackRead
  have wr := path.writable h.outputWrite
  have window (j : Nat) (hj : j ≤ 4) :
      (Access.read (t.reg 2 + BitVec.ofNat 64 (224 + 8 * j)) .double).permitted t.mem = true := by
    have addr : (stack s).base + BitVec.ofNat 64 (1216 + 8 * j) =
        t.reg 2 + BitVec.ofNat 64 (224 + 8 * j) := by
      rw [ready.sp]
      unfold stack Crypto.HMACSHA256.stackRegion
      simp only [BitVec.ofNat_add]
      bv_omega
    rw [← addr]
    exact read.window _ (by omega) (by change 1216 + 8 * j + 8 ≤ 1392; omega)
  obtain ⟨_, _, _, mem, sp, dest⟩ := tag_sites t
  refine ⟨⟨?_, rfl, trivial⟩, tail_grants _ ?_ ?_⟩
  · change ((Access.read (t.reg 2 + BitVec.ofNat 64 (224 + 8 * 4)) .double).permitted
      t.mem && true) = true
    rw [window _ (by decide)]; rfl
  · intro j hj
    rw [dest, ready.dest, mem]
    have access := wr.bytes _ (caller_region_contains_offset _ wr.extent j hj)
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using access
  · intro j hj
    rw [sp, mem]
    exact window _ (by omega)

end Discv5.Imported.Secp256k1ECDH.RISCV64
