import ImportedProofs.Secp256k1PointMul.X86_64.Mask
import ImportedProofs.Secp256k1PointMul.X86_64.Shared
import ImportedProofs.Secp256k1PointAdd.X86_64.Admission

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event DataByte byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

private theorem effective_limb (index : Fin 256) (s : Cpu) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 index.val) :
    let before := execute (maskCode.take 2) s
    (Ea.mk (some .rbp) (some .rax) .s8 0 false none false (by decide)).addr before (before.rip + 5#64) =
      limbAddress s index := by
  have bytes := (by decide +kernel : ∀ i : Fin 256,
    (BitVec.ofNat 64 i.val >>> 6) * 8#64 = BitVec.ofNat 64 (8 * (i.val / 64))) index
  simp only [maskCode, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_reg .q .rax .r12 live,
    step_shift_reg_nonzero .shr .q .rax _ (by exact live) (by decide)]
  have full (w : Val) : w &&& 0xffffffffffffffff#64 = w := BitVec.and_allOnes
  simp (config := {decide := true}) [Ea.addr, Ea.offset, Scale.toVal, Cpu.getReg, Regs.get_set_ne,
    Value.writeView, Value.trunc, Size.mask, full, Flags.shiftCount, limbAddress, counter, bytes]

theorem mask_grants {a : Authority} (s : Cpu) (index : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 index.val)
    (read : ∀ p, DataByte ⟨false, limbAddress s index, 8⟩ p → canonical p = true ∧ a.readable p) :
    WrapperGrants a maskCode s := by
  have access : wrapperAccesses (execute (maskCode.take 2) s) maskCode[2] =
      some [⟨false, limbAddress s index, 8⟩] := by
    change some [DataAccess.mk false ((Ea.mk (some .rbp) (some .rax) .s8 0 false none false (by decide)).addr
      (execute (maskCode.take 2) s) ((execute (maskCode.take 2) s).rip + 5#64)) 8] = _
    rw [effective_limb index s live counter]
  have one : ∀ x ∈ ([⟨false, limbAddress s index, 8⟩] : List DataAccess), ∀ p,
      DataByte x p → canonical p = true ∧ (if x.write then a.writable p else a.readable p) := by
    intro x mem p hit
    obtain rfl := List.mem_singleton.mp mem
    exact read p hit
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨_, access, one⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem limb_value (w : Words) (i : Fin 4) :
    scalarLimb w.value i.val = (match i.val with
      | 0 => w.low | 1 => w.midLow | 2 => w.midHigh | _ => w.high) := by
  apply BitVec.eq_of_toNat_eq
  have l := w.low.isLt
  have ml := w.midLow.isLt
  have mh := w.midHigh.isLt
  have h := w.high.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases indices with hi | hi | hi | hi <;>
    simp only [scalarLimb, Words.value, Crypto.P256.ModAdd.B, BitVec.toNat_ofNat, hi, Nat.reduceMul,
      Nat.reducePow, Nat.div_one] at * <;> omega

theorem scalarAt_bound (s : Cpu) : scalarAt s < 2 ^ 256 :=
  (readLimbs s.mem (scalar s).base).value_lt

theorem scalar_at_limb {base : Val} {s : Cpu} (inv : Invocation base)
    (same : ∀ p, (scalar inv.cpu).Contains p → s.mem.read p = inv.cpu.mem.read p)
    (sc : s.regs.get .rbp = (scalar inv.cpu).base) (i : Fin 256) :
    s.mem.readSize .q (limbAddress s i) = scalarLimb (scalarAt inv.cpu) (i.val / 64) := by
  rw [limbAddress, sc, readWord_agree inv.scalarValid _ (scalar_limb_fits i) same]
  let index : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  change _ = scalarLimb (readLimbs inv.cpu.mem (scalar inv.cpu).base).value index.val
  rw [limb_value]
  change inv.cpu.mem.readSize .q ((scalar inv.cpu).base + BitVec.ofNat 64 (8 * index.val)) = _
  have indices : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 := by
    have := index.isLt
    omega
  rcases indices with hi | hi | hi | hi <;> simp [hi, readLimbs, ← byteView_read64]

theorem execute_mask {base : Val} {inv : Invocation base} {s : Cpu}
    (pc : s.rip = base + 0x13e#64) (live : s.ms = none) (shared : Shared inv s)
    (index : Fin 256) (counter : s.regs.get .r12 = BitVec.ofNat 64 index.val)
    (sc : s.regs.get .rbp = (scalar inv.cpu).base)
    (same : ∀ p, (scalar inv.cpu).Contains p → s.mem.read p = inv.cpu.mem.read p) :
    Masked s (execute maskCode s) ((scalarAt inv.cpu).testBit index.val) ∧
      LinkedReplay (familyAt base) inv.authority s (wrapperEvents maskCode s) (execute maskCode s) := by
  have grants := mask_grants s index live counter (by
    rw [limbAddress, sc]
    exact Secp256k1PointAdd.X86_64.Readable.window inv.scalarRead inv.scalarValid _ _ (scalar_limb_fits index))
  have effect := mask_effect s index live counter (scalarAt inv.cpu) (scalar_at_limb inv same sc index)
  exact ⟨effect, fragment_replay mask_decodes pc (shared.image .wrapper) (inv.code .wrapper) grants effect.live⟩

theorem mask_public {s t : Cpu} (index : Fin 256)
    (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none)
    (endS : (execute maskCode s).ms = none) (endT : (execute maskCode t).ms = none)
    (counterS : s.regs.get .r12 = BitVec.ofNat 64 index.val)
    (counterT : t.regs.get .r12 = BitVec.ofNat 64 index.val)
    (scalarPointer : s.regs.get .rbp = t.regs.get .rbp) :
    wrapperEvents maskCode s = wrapperEvents maskCode t := by
  apply fragment_public mask_decodes pc endS endT
  intro i
  have bound := i.isLt
  change i.val < 8 at bound
  have casesI : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 := by omega
  rcases casesI with h | h | h | h | h | h | h | h <;>
    rw [show i = ⟨_, h ▸ i.isLt⟩ from Fin.ext h]
  all_goals try rfl
  let address := Ea.mk (some .rbp) (some .rax) .s8 0 false none false (by decide)
  let a := execute (maskCode.take 2) s
  let b := execute (maskCode.take 2) t
  change some [DataAccess.mk false (address.addr a (a.rip + 5#64)) 8] =
    some [DataAccess.mk false (address.addr b (b.rip + 5#64)) 8]
  rw [effective_limb index s liveS counterS, effective_limb index t liveT counterT]
  simp only [limbAddress, scalarPointer]

end Discv5.Imported.Secp256k1PointMul.X86_64
