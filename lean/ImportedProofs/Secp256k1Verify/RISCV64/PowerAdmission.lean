import ImportedProofs.Secp256k1Verify.RISCV64.PowerGeometry
import ImportedProofs.Secp256k1Verify.RISCV64.Borrow

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModPow.RISCV64 (Invocation imagesAt codeRegion Readable Writable input configuration exponentInput
  scopeAt initialModulus initialInverse initialBase initialOne)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (scopedView view_readable view_writable view_executable view_loaded view_scoped Readable.replay Writable.replay
    Readable.slice Writable.slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

private def powerRoutine : Crypto.P256.ModPow.RISCV64.Image → Image
  | .power => .lift .power
  | .multiply => .lift .multiply

private theorem power_fetch (s : CPU) (r : Crypto.P256.ModPow.RISCV64.Image) :
    codeRegion (powerBase s) r = fetchRegion s.pc (powerRoutine r) := by
  cases r
  · unfold codeRegion fetchRegion powerBase powerRoutine
    change (⟨s.pc + 0x10b0#64, _⟩ : Crypto.Baseline.Region) = ⟨s.pc + 0x750#64 + 0x960#64, _⟩
    rw [BitVec.add_assoc]
    rfl
  · unfold codeRegion fetchRegion powerBase powerRoutine
    change (⟨s.pc + 0x10b0#64 + 0xd0#64, _⟩ : Crypto.Baseline.Region) = ⟨s.pc + 0x750#64 + 0xa30#64, _⟩
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl

private theorem power_loaded {s e : CPU} (parent : Loaded (images s.pc) e.mem) :
    Loaded (imagesAt (powerBase s)) e.mem := by
  have addr (r : Crypto.P256.ModPow.RISCV64.Image) : ((imagesAt (powerBase s)).address r) =
      ((images s.pc).address (powerRoutine r)) :=
    congrArg Crypto.Baseline.Region.base (power_fetch s r)
  refine ⟨?_, ?_⟩
  · intro r
    cases r
    · simpa only [addr .power, powerRoutine] using parent.bytes (.lift .power)
    · simpa only [addr .multiply, powerRoutine] using parent.bytes (.lift .multiply)
  · intro r
    cases r
    · simpa only [addr .power, powerRoutine] using parent.readOnly (.lift .power)
    · simpa only [addr .multiply, powerRoutine] using parent.readOnly (.lift .multiply)

noncomputable def inverseView (s e : CPU) : CPU := scopedView (scopeAt (powerBase s) e) e

theorem CallableEntry.power_admission {s u e : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre e) (called : CallOperands inverseSite s.pc u e)
    (sp : u.reg 2 = s.reg 2 - 944#64) (orderPtr : u.reg 25 = s.pc + 0x1820#64)
    (modulo : Modulus (initialModulus e) (initialInverse e))
    (reduced : initialBase e < initialModulus e)
    (one : initialOne e = encodeMont (initialModulus e) 1) :
    ∃ inv : Invocation (powerBase s), inv.cpu = inverseView s e := by
  let h := c.geometry
  let scope := scopeAt (powerBase s) e
  let g := inverse_geometry sp orderPtr called
  let rd := Readable.replay h.stackRead past
  let wr := Writable.replay h.stackWrite past
  let img := Readable.replay h.imageRead past
  have workFits : 784 + 208 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have resultFits : 1632 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have sourceFits : 1728 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have exponentFits : 0x1948 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have tableFits : 0x1820 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have workRead : Readable e.mem (Crypto.P256.ModPow.RISCV64.stack e) := by
    rw [g.work]
    exact Readable.slice rd 784 208 (by decide) workFits
  have workWrite : Writable e.mem (Crypto.P256.ModPow.RISCV64.stack e) := by
    rw [g.work]
    exact Writable.slice wr 784 208 (by decide) workFits
  have sourceRead : Readable e.mem (input e) := by rw [g.source]; exact Readable.slice rd 1728 32 (by decide) sourceFits
  have targetWrite : Writable e.mem (Crypto.P256.ModPow.RISCV64.destination e) := by
    rw [g.output]
    exact Writable.slice wr 1632 32 (by decide) resultFits
  have expRead : Readable e.mem (exponentInput e) := by rw [g.exponent]; exact Readable.slice img 0x1948 32 (by decide) exponentFits
  have tableRead : Readable e.mem (configuration e) := by rw [g.config]; exact Readable.slice img 0x1820 72 (by decide) tableFits
  have workInside := regionSlice_inside (stack s) 784 208 rd.extent workFits
  have resultInside := regionSlice_inside (stack s) 1632 32 rd.extent resultFits
  have expInside := regionSlice_inside (linked s) 0x1948 32 img.extent exponentFits
  have tblInside := regionSlice_inside (linked s) 0x1820 72 img.extent tableFits
  have targetSource : (Crypto.P256.ModPow.RISCV64.destination e).Disjoint (input e) := by
    rw [g.output, g.source]
    exact regionSlices_disjoint _ 1632 32 1728 32 rd.extent (by decide) sourceFits
  have resultExponent : (Crypto.P256.ModPow.RISCV64.destination e).Disjoint (exponentInput e) := by
    rw [g.output, g.exponent]
    exact disjoint_subsets h.stackImage resultInside expInside
  have resultTable : (Crypto.P256.ModPow.RISCV64.destination e).Disjoint (configuration e) := by
    rw [g.output, g.config]
    exact disjoint_subsets h.stackImage resultInside tblInside
  have scopeCode (r : Crypto.P256.ModPow.RISCV64.Image) : (codeRegion (powerBase s) r).Valid := by
    rw [power_fetch]
    unfold fetchRegion
    rw [image_address]
    exact regionSlice_valid (linked s) (imageOffset (powerRoutine r)) _ img.extent
      (image_fits s.pc (powerRoutine r))
  have codeEven (r : Crypto.P256.ModPow.RISCV64.Image) : ((imagesAt (powerBase s)).address r).toNat % 2 = 0 := by
    have align := (h.executable (powerRoutine r)).align
    have same := congrArg Crypto.Baseline.Region.base (power_fetch s r)
    exact (congrArg (fun p : Addr => p.toNat % 2) same).trans align
  have returnEven : (e.reg 1).toNat % 2 = 0 := by
    rw [called.link, BitVec.toNat_add]
    have align : s.pc.toNat % 2 = 0 := (h.executable .verify).align
    change (s.pc.toNat + 0x5e4) % 2^64 % 2 = 0
    omega
  have execGrant (r : Crypto.P256.ModPow.RISCV64.Image) :
      (inverseView s e).mem.canExec (codeRegion (powerBase s) r).base (codeRegion (powerBase s) r).bytes = true := by
    apply view_executable
    · rw [power_fetch]
      rw [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm past.keeps_permissions]
      exact c.fetch (powerRoutine r)
    · intro i hi
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (scopeCode r) i hi⟩)
  obtain ⟨room, align⟩ := inverse_stack h sp called
  let inv : Invocation (powerBase s) := {
    cpu := inverseView s e
    pc := called.pc
    code := view_loaded (power_loaded (past.keeps_code h.loaded))
    codeExtent := scopeCode
    codeAligned := codeEven
    codeExecutable := execGrant
    stackAvailable := room
    stackAligned := align
    returnAligned := returnEven
    source := view_readable sourceRead (fun p hit => .inl (.inr ⟨.inl hit, fun other => targetSource p ⟨other, hit⟩⟩))
    exponent := view_readable expRead (fun p hit => .inl (.inr ⟨.inr (.inl hit), fun other => resultExponent p ⟨other, hit⟩⟩))
    table := view_readable tableRead (fun p hit => .inl (.inr ⟨.inr (.inr hit), fun other => resultTable p ⟨other, hit⟩⟩))
    target := view_writable (scope := scope) targetWrite (fun _ hit => .inr hit)
    stackRead := (view_readable (scope := scope) workRead (fun _ hit => .inr (.inl hit))).bytes
    stackWrite := (view_writable (scope := scope) workWrite (fun _ hit => .inl hit)).bytes
    stackInput := by
      change (Crypto.P256.ModPow.RISCV64.stack e).Disjoint (input e)
      rw [g.work, g.source]
      exact regionSlices_disjoint _ 784 208 1728 32 rd.extent (by decide) sourceFits
    stackExponent := by change (Crypto.P256.ModPow.RISCV64.stack e).Disjoint (exponentInput e); rw [g.work, g.exponent]
                        exact disjoint_subsets h.stackImage workInside expInside
    stackConfig := by change (Crypto.P256.ModPow.RISCV64.stack e).Disjoint (configuration e); rw [g.work, g.config]
                      exact disjoint_subsets h.stackImage workInside tblInside
    stackTarget := by change (Crypto.P256.ModPow.RISCV64.stack e).Disjoint (Crypto.P256.ModPow.RISCV64.destination e); rw [g.work, g.output]
                      exact regionSlices_disjoint _ 784 208 1632 32 rd.extent (by decide) resultFits
    operands := modulo
    reduced := reduced
    one := one
    permissions := view_scoped _ _
  }
  exact ⟨inv, rfl⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
