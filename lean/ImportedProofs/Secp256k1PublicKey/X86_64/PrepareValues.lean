import ImportedProofs.Secp256k1PublicKey.X86_64.PrepareResources

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.X86_64 (byteView byteView_read64 byteView_read)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Secp256k1PointMul.X86_64 (ValueAt pointAt Reduced)

theorem writes_word (m : Mem) (base : Val) (v : Nat → Val) (n i : Nat)
    (index : i < n) (extent : 8 * n < 2 ^ 64) :
    (writes m base v n).readSize .q (base + BitVec.ofNat 64 (8 * i)) = v i := by
  rw [byteView_read64, writes_byteView]
  exact writeWords_word _ _ _ _ _ index extent

theorem writes_outside (m : Mem) (r : Region) (extent : r.Valid) (n : Nat) (v : Nat → Val)
    (fit : 8 * n ≤ r.bytes) (p : Val) (outside : ¬r.Contains p) :
    (writes m r.base v n).read p = m.read p := by
  have same := writeWords_outside (byteView m) r.base v n p
    (fit.trans (caller_outside_delta r extent p outside))
  rw [← writes_byteView] at same
  simpa only [byteView_read] using read8_of_cell p same

theorem qword_agreement {m n : Mem} (p : Val)
    (same : ∀ i < 8, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    m.readSize .q p = n.readSize .q p :=
  Mem.readN_congr _ _ _ 8 same

theorem limbs_agreement {m n : Mem} (p : Val)
    (same : ∀ i < 32, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    readLimbs m p = readLimbs n p := by
  have word (off : Nat) (valid : off + 8 ≤ 32) : m.readSize .q (p + BitVec.ofNat 64 off) =
      n.readSize .q (p + BitVec.ofNat 64 off) := by
    apply qword_agreement
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [readLimbs, low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

private theorem read_written (m : Mem) (base : Val) (v : Nat → Val) (n off : Nat)
    (number : off + 4 ≤ n) (extent : 8 * n < 2 ^ 64) :
    readLimbs (writes m base v n) (base + BitVec.ofNat 64 (8 * off)) =
      ⟨v off, v (off + 1), v (off + 2), v (off + 3)⟩ := by
  simp only [readLimbs, BitVec.add_assoc, ← BitVec.ofNat_add]
  have first := writes_word m base v n off (by omega) extent
  have second := writes_word m base v n (off + 1) (by omega) extent
  have third := writes_word m base v n (off + 2) (by omega) extent
  have fourth := writes_word m base v n (off + 3) (by omega) extent
  rw [Nat.mul_add] at second third fourth
  rw [first, second, third, fourth]

structure PreparationValues (base : Val) (s : Cpu) : Prop where
  x : (readLimbs s.mem (xyRecord base).base).value = generatorXM
  y : (readLimbs s.mem ((xyRecord base).base + 32#64)).value = generatorYM
  z : (readLimbs s.mem (zRecord base).base).value = generatorZM
  xySaved : (savedArea s).Disjoint (xyRecord base)
  zSaved : (savedArea s).Disjoint (zRecord base)

structure PreparedInputs (s t : Cpu) : Prop where
  scalar : ValueAt t.mem (t.regs.get .rsp) = scalarOf s
  reduced : Reduced t.mem (t.regs.get .rsp + 32#64)
  point : pointAt t.mem (t.regs.get .rsp + 32#64) = generator
  localFrame : ∀ a, ¬(localArea s).Contains a → t.mem.read a = (saveState s).mem.read a

attribute [local irreducible] writes zStart keyed readLimbs

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in

theorem prepared_inputs {base : Val} {s u t : Cpu} {a : Crypto.Baseline.Authority}
    (entry : EntryResources base s a) (h : PreparationResources base s a) (values : PreparationValues base s)
    (d : Dispatched base s u) (valid : validScalar (scalarOf s)) (p : Prepared u t) : PreparedInputs s t := by
  have pc : u.rip = base + 0x71#64 := by
    unfold scalarOf at valid
    rw [d.rip, if_pos valid]
  let frame := localArea s
  let xy := regionSlice frame 32 64
  let z := regionSlice frame 96 32
  let k := regionSlice frame 0 32
  have extent := h.localValid
  have keyAt : k.base = u.regs.get .rsp := by
    rw [d.stack]
    simp [k, frame, localArea, regionSlice]
  have xyAt : xy.base = u.regs.get .rsp + 32#64 := by rw [d.stack]; rfl
  have zAt : z.base = u.regs.get .rsp + 96#64 := by rw [d.stack]; rfl
  have key : ∀ q, ¬k.Contains q → (keyed u).read q = u.mem.read q := by
    intro q away
    unfold keyed
    rw [← keyAt]
    exact writes_outside _ k (regionSlice_valid _ _ _ extent (by change 32 ≤ 296; decide)) 4 _
      (by change 32 ≤ 32; decide) q away
  have xyFrame : ∀ q, ¬xy.Contains q → (zStart u).mem.read q = (keyed u).read q := by
    intro q away
    rw [p.xyMem, ← xyAt]
    exact writes_outside _ xy (regionSlice_valid _ _ _ extent (by change 96 ≤ 296; decide)) 8 _
      (by change 64 ≤ 64; decide) q away
  have zFrame : ∀ q, ¬z.Contains q → t.mem.read q = (zStart u).mem.read q := by
    intro q away
    rw [p.memory, ← zAt]
    exact writes_outside _ z (regionSlice_valid _ _ _ extent (by change 128 ≤ 296; decide)) 4 _
      (by change 32 ≤ 32; decide) q away
  have sep {off n next m : Nat} (separate : off + n ≤ next) (fits : next + m ≤ 296) :
      (regionSlice frame off n).Disjoint (regionSlice frame next m) :=
    regionSlices_disjoint _ _ _ _ _ extent separate fits
  have preserve {q : Region} (qvalid : q.Valid) {m n : Mem} (keep : ∀ a, q.Contains a → m.read a = n.read a)
      (off : Nat) (fit : off + 32 ≤ q.bytes) :
      readLimbs m (q.base + BitVec.ofNat 64 off) = readLimbs n (q.base + BitVec.ofNat 64 off) := by
    apply limbs_agreement
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (caller_region_contains_offset _ qvalid _ (by omega))
  have saved {q : Region} (qvalid : q.Valid) (away : (savedArea s).Disjoint q) (off : Nat)
      (fit : off + 32 ≤ q.bytes) :
      readLimbs u.mem (q.base + BitVec.ofNat 64 off) = readLimbs s.mem (q.base + BitVec.ofNat 64 off) := by
    rw [d.memory]
    have word (i : Nat) (inside : off + i + 8 ≤ q.bytes) :
        (saveState s).mem.readSize .q (q.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
          s.mem.readSize .q (q.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact saved_word_kept entry.savedValid qvalid away (off + i) inside
    have low := word 0 (by omega)
    simp only [BitVec.add_zero] at low
    simp only [readLimbs, low, word 8 (by omega), word 16 (by omega), word 24 (by omega)]
  have member {off n : Nat} (fit : off + n ≤ 296) : ∀ p,
      (regionSlice frame off n).Contains p → frame.Contains p :=
    regionSlice_inside _ _ _ extent fit
  have keyTable {q : Region} (away : frame.Disjoint q) :
      ∀ qaddr, q.Contains qaddr → (keyed u).read qaddr = u.mem.read qaddr :=
    fun qaddr present => key qaddr (fun inside => away qaddr ⟨member (by decide : 0 + 32 ≤ 296) _ inside,present⟩)
  have sameXY (off : Nat) (fit : off + 32 ≤ 64) :
      readLimbs (keyed u) ((xyRecord base).base + BitVec.ofNat 64 off) =
        readLimbs s.mem ((xyRecord base).base + BitVec.ofNat 64 off) :=
    (preserve h.xyValid (keyTable h.xyAway) off fit).trans (saved h.xyValid values.xySaved off fit)
  have sameZ : readLimbs (zStart u).mem ((zRecord base).base + BitVec.ofNat 64 0) =
      readLimbs s.mem ((zRecord base).base + BitVec.ofNat 64 0) :=
    (preserve h.zValid (fun addr hit =>
      (xyFrame addr (fun hx => h.zAway addr ⟨member (by decide : 32 + 64 ≤ 296) _ hx,hit⟩)).trans
        (keyTable h.zAway addr hit)) 0 (by change 32 ≤ 32; decide)).trans
      (saved h.zValid values.zSaved 0 (by change 32 ≤ 32; decide))
  have keyEq : readLimbs (keyed u) k.base = limbs u := by
    rw [keyAt, keyed]
    have words := read_written u.mem (u.regs.get .rsp)
      (fun i => (#[u.regs.get .r8, u.regs.get .r9, u.regs.get .r10, u.regs.get .r11])[i]!) 4 0 (by decide) (by decide)
    rw [show (u.regs.get .rsp + BitVec.ofNat 64 (8 * 0)) = u.regs.get .rsp by simp] at words
    exact words
  have xyData (off : Nat) (which : off = 0 ∨ off = 4) :
      readLimbs (zStart u).mem (xy.base + BitVec.ofNat 64 (8 * off)) =
        readLimbs (keyed u) ((xyRecord base).base + BitVec.ofNat 64 (8 * off)) := by
    have table : u.rip + 0x2507#64 = (xyRecord base).base := by rw [pc]; simp [xyRecord, BitVec.add_assoc]
    rw [p.xyMem, ← xyAt, table, read_written _ _ _ _ _ (by rcases which with rfl | rfl <;> decide) (by decide)]
    rcases which with rfl | rfl <;> simp [readLimbs, BitVec.add_assoc]
  have zData : readLimbs t.mem z.base = readLimbs (zStart u).mem (zRecord base).base := by
    have table : u.rip + 0x2437#64 + 40#64 = (zRecord base).base := by rw [pc]; simp [zRecord, BitVec.add_assoc]
    have words := read_written (zStart u).mem (u.regs.get .rsp + 96#64)
      (fun i => (zStart u).mem.readSize .q (u.rip + 0x2437#64 + BitVec.ofNat 64 (40 + 8 * i))) 4 0
      (by decide) (by decide)
    have start : u.regs.get .rsp + 96#64 + BitVec.ofNat 64 (8 * 0) = u.regs.get .rsp + 96#64 := by simp
    rw [start] at words
    rw [zAt, p.memory, words]
    have addresses (i : Nat) : u.rip + 0x2437#64 + BitVec.ofNat 64 (40 + 8 * i) =
        (zRecord base).base + BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← table]
    rw [readLimbs]
    simp only [Nat.zero_add]
    have a0 := (addresses 0).trans (BitVec.add_zero _)
    rw [a0, addresses 1, addresses 2, addresses 3]
  have keepK {m n : Mem} (keep : ∀ q, k.Contains q → m.read q = n.read q) :
      readLimbs m k.base = readLimbs n k.base := by
    have e := preserve (regionSlice_valid _ _ _ extent (by change 32 ≤ 296; decide)) keep 0 (by
      change 32 ≤ 32; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using e
  have outK := (keepK (fun q inside =>
    (zFrame q (fun hz => sep (by decide : 0 + 32 ≤ 96) (by decide : 96 + 32 ≤ 296) q ⟨inside,hz⟩)).trans
      (xyFrame q (fun hx => sep (by decide : 0 + 32 ≤ 32) (by decide : 32 + 64 ≤ 296) q ⟨inside,hx⟩)))).trans keyEq
  have outXY (off : Nat) (fit : off + 32 ≤ 64) :=
    preserve (regionSlice_valid _ _ _ extent (by change 96 ≤ 296; decide))
      (fun q inside => zFrame q (fun hz => sep (by decide : 32 + 64 ≤ 96) (by decide : 96 + 32 ≤ 296) q ⟨inside,hz⟩)) off fit
  have zero : BitVec.ofNat 64 0 = 0#64 := rfl
  have xx := (outXY 0 (by decide)).trans ((xyData 0 (.inl rfl)).trans (sameXY 0 (by decide)))
  have yy := (outXY 32 (by decide)).trans ((xyData 4 (.inr rfl)).trans (sameXY 32 (by decide)))
  simp only [Nat.mul_zero, zero, BitVec.add_zero] at xx sameZ
  have keyValue : ValueAt t.mem (t.regs.get .rsp) = scalarOf s := by
    rw [valueAt_limbs, p.stack, ← keyAt, outK, d.scalar]
    exact decode_private_at _ _
  have vx : ValueAt t.mem (t.regs.get .rsp + 32#64) = generatorXM := by
    rw [valueAt_limbs, p.stack, ← xyAt, xx]
    exact values.x
  have vy : ValueAt t.mem (t.regs.get .rsp + 32#64 + 32#64) = generatorYM := by
    rw [valueAt_limbs, p.stack, ← xyAt, yy]
    exact values.y
  have vz : ValueAt t.mem (t.regs.get .rsp + 32#64 + 64#64) = generatorZM := by
    rw [valueAt_limbs, p.stack, BitVec.add_assoc, show 32#64 + 64#64 = 96#64 by decide, ← zAt, zData, sameZ]
    exact values.z
  refine ⟨keyValue, ⟨vx ▸ generator_reduced.1, vy ▸ generator_reduced.2.1, vz ▸ generator_reduced.2.2⟩, ?_, ?_⟩
  · change Secp256k1PointDouble.montgomeryPoint (ValueAt t.mem (t.regs.get .rsp + 32#64))
      (ValueAt t.mem (t.regs.get .rsp + 32#64 + 32#64)) (ValueAt t.mem (t.regs.get .rsp + 32#64 + 64#64)) = generator
    rw [vx, vy, vz]
    exact generator_decode
  · intro addr away
    rw [← d.memory]
    exact (zFrame addr (fun whereZ => away (member (by decide : 96 + 32 ≤ 296) _ whereZ))).trans
      ((xyFrame addr (fun whereXY => away (member (by decide : 32 + 64 ≤ 296) _ whereXY))).trans
        (key addr (fun whereKey => away (member (by decide : 0 + 32 ≤ 296) _ whereKey))))

end Discv5.Imported.Secp256k1PublicKey.X86_64
