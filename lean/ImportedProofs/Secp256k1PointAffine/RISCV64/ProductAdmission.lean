import ImportedProofs.Secp256k1PointAffine.RISCV64.ProductGeometry

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice frame_base_end)
open Crypto.P256.ModMul.RISCV64 (stackRegion resultRegion leftRegion rightRegion constantRegion Footprints Invocation)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private abbrev lowerScope := Crypto.P256.ModMul.RISCV64.scope
private abbrev lowerCode := Crypto.P256.ModMul.RISCV64.codeRegion

noncomputable def productView (site : ProductSite) (base : Addr) (t : CPU) : CPU :=
  scopedView (lowerScope (mulBase base) (site.callee t)) (site.callee t)

theorem productView_octets (site : ProductSite) (base : Addr) (t : CPU) :
    OctetAgreement (productView site base t) (site.callee t) := view_octets _ _

theorem productView_scope (site : ProductSite) (base : Addr) (t : CPU) :
    lowerScope (mulBase base) (productView site base t) = lowerScope (mulBase base) (site.callee t) := rfl

private theorem exact_code_region (s : CPU) :
    lowerCode (mulBase s.pc) = Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) .multiply := by
  rw [power_code_region]
  change Region.mk (mulBase s.pc) _ = Region.mk ((familyAt s.pc).address .multiply) _
  rw [multiply_address]
  rfl

theorem mul_code_in_image {s : CPU} (c : WrapperEntry s) (p : Addr)
    (h : (lowerCode (mulBase s.pc)).Contains p) : (callImage s).Contains p := by
  rw [exact_code_region] at h
  exact code_inside c .multiply p h

theorem mul_code_valid {s : CPU} (c : WrapperEntry s) : (lowerCode (mulBase s.pc)).Valid := by
  rw [exact_code_region]
  exact power_code_valid c .multiply

private theorem product_separated {s t : CPU} (c : WrapperEntry s) (site : ProductSite)
    (p : Pointers s t) (e : ProductCalled site s.pc t (site.callee t)) :
    ∀ q, (lowerScope (mulBase s.pc) (site.callee t)).exclusive q →
      ¬ (lowerScope (mulBase s.pc) (site.callee t)).shared q := by
  intro q exc shared
  rcases exc with result | stack
  · rcases shared with code | data
    · apply c.outputCode q ⟨?_, mul_code_in_image c q code⟩
      rw [product_output p e] at result
      exact result_in_parent c site q result
    · exact data.2 result
  · rw [product_stack p e] at stack
    rcases shared with code | data
    · exact c.stackCode q ⟨stack_in_parent c q stack, mul_code_in_image c q code⟩
    · rcases data.1 with left | right | table
      · rw [product_left p e] at left
        exact stack_left c site q ⟨stack, left⟩
      · rw [product_right p e] at right
        exact stack_right c site q ⟨stack, right⟩
      · rw [product_table p e] at table
        exact stack_table c q ⟨stack, table⟩

private theorem operand_protected {s : CPU} {base : Addr} {q : Addr}
    (hit : (leftRegion s).Contains q ∨ (rightRegion s).Contains q ∨ (constantRegion s).Contains q) :
    (lowerScope base s).protected q := by
  by_cases output : (resultRegion s).Contains q
  · exact .inr (.inl output)
  · exact .inl (.inr ⟨hit, output⟩)

structure ProductOperands (site : ProductSite) (s t : CPU) : Prop where
  modulus : (readLimbs t.mem (productTable s).base).value = prime
  n0 : (t.mem.read64 ((productTable s).base + 32#64)).toNat = 0xd838091dd2253531
  lhs : (readLimbs t.mem (productLeft s site).base).value < prime
  rhs : (readLimbs t.mem (productRight s site).base).value < prime

set_option maxRecDepth 16000 in
noncomputable def productInvocation {s t : CPU} (c : WrapperEntry s) (site : ProductSite)
    (ptr : Pointers s t) (memory : NativeMemory s t) (pc : t.pc = s.pc + BitVec.ofNat 64 site.startOffset)
    (spec : ProductOperands site s t) : Invocation (mulBase s.pc) := by
  let live := site.callee t
  let thin := productView site s.pc t
  let sc := lowerScope (mulBase s.pc) live
  have view : thin = scopedView sc live := rfl
  have e := site.call_effect t pc
  have stack : stackRegion live = productStack s := product_stack ptr e
  have output : resultRegion live = productOutput s site := product_output ptr e
  have left : leftRegion live = productLeft s site := product_left ptr e
  have right : rightRegion live = productRight s site := product_right ptr e
  have table : constantRegion live = productTable s := product_table ptr e
  have stackRd : Readable live.mem (stackRegion live) := by
    rw [stack, e.memory]
    exact Readable.slice memory.stackRead 176 32 (by decide) (by change 208 ≤ 384; decide)
  have stackWr : Writable live.mem (stackRegion live) := by
    rw [stack, e.memory]
    exact Writable.slice memory.stackWrite 176 32 (by decide) (by change 208 ≤ 384; decide)
  have outputWr : Writable live.mem (resultRegion live) := by
    rw [output, e.memory]
    exact Writable.slice memory.outputWrite site.coordinate.toNat 32 site.coordinate_aligned site.coordinate_fit
  have leftRd : Readable live.mem (leftRegion live) := by
    rw [left, e.memory, productLeft]
    split
    · exact Readable.slice memory.outputRead site.coordinate.toNat 32 site.coordinate_aligned site.coordinate_fit
    · exact Readable.slice memory.inputRead site.coordinate.toNat 32 site.coordinate_aligned (by
        change _ ≤ 96
        have := site.coordinate_fit
        omega)
  have rightRd : Readable live.mem (rightRegion live) := by
    rw [right, e.memory]
    exact Readable.slice memory.stackRead site.rhsOffset 32 site.rhs_aligned site.rhs_fit
  have tableRd : Readable live.mem (constantRegion live) := by
    rw [table, e.memory]
    exact Readable.slice memory.fieldRead 0 40 (by decide) (by change 40 ≤ 72; decide)
  have liveCode : Crypto.RISCV64.Linked.Loaded (familyAt s.pc) live.mem := by rw [e.memory]; exact memory.image
  have stackRd' := view_readable (scope := sc) stackRd (fun _ h => Or.inr (Or.inr h))
  have stackWr' := view_writable (scope := sc) stackWr (fun _ h => Or.inr h)
  have outputWr' := view_writable (scope := sc) outputWr (fun _ h => Or.inl h)
  have leftRd' := view_readable (scope := sc) leftRd (fun _ h => operand_protected (.inl h))
  have rightRd' := view_readable (scope := sc) rightRd (fun _ h => operand_protected (.inr (.inl h)))
  have tableRd' := view_readable (scope := sc) tableRd (fun _ h => operand_protected (.inr (.inr h)))
  have viewEq := productView_octets site s.pc t
  have mBase : live.reg 13 = (productTable s).base := congrArg Region.base table
  have lhsBase : live.reg 11 = (productLeft s site).base := congrArg Region.base left
  have rhsBase : live.reg 12 = (productRight s site).base := congrArg Region.base right
  have thinReg (r : Crypto.RISCV64.Reg) : thin.reg r = live.reg r := rfl
  have mVal : (readLimbs thin.mem (thin.reg 13)).value = prime := by
    rw [thinReg, limbs_octets viewEq.memory, e.memory, mBase, spec.modulus]
  have nVal : (thin.mem.read64 (thin.reg 13 + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [thinReg, viewEq.memory.read64, e.memory, mBase, spec.n0]
  have cpuSp : (thin.reg 2).toNat % 16 = 0 := by
    rw [thinReg, e.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide), ptr.sp]
    exact (power_room c (power_entry s)).2 |> fun h => (congrArg (fun v : Addr => v.toNat % 16)
      (power_entry s).stack) ▸ h
  refine
    { cpu := thin
      pc := viewEq.pc.trans e.pc
      code := product_load (view_loaded (scope := sc) liveCode)
      codeValid := mul_code_valid c
      codeAlign := mul_even c
      executable := ?_
      regions := ?_
      separated := product_separated c site ptr e
      stackAlign := cpuSp
      linkAlign := by rw [thinReg, e.link]; exact product_link_even c site
      leftAlign := leftRd.aligned
      rightAlign := rightRd.aligned
      resultAlign := outputWr.aligned
      constantsAlign := tableRd.aligned
      permissions := view_scoped _ _
      leftRead := leftRd'.bytes
      rightRead := rightRd'.bytes
      constantsRead := tableRd'.bytes
      resultWrite := outputWr'.bytes
      stackRead := stackRd'.bytes
      stackWrite := stackWr'.bytes
      constants := by rw [mVal, nVal]; exact record_inverse
      leftBound := ?_
      rightBound := ?_ }
  · have exec : live.mem.canExec (mulBase s.pc) (lowerCode (mulBase s.pc)).bytes = true := by
      rw [e.memory]
      exact memory.multiplyExec
    apply view_executable exec
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ (mul_code_valid c) i hi))
  · refine ⟨stackRd.extent, outputWr.extent, leftRd.extent, rightRd.extent, tableRd.extent, ?_, ?_, ?_, ?_⟩
    · change (stackRegion live).Disjoint (resultRegion live)
      rw [stack, output]
      exact stack_result c site
    · change (stackRegion live).Disjoint (leftRegion live)
      rw [stack, left]
      exact stack_left c site
    · change (stackRegion live).Disjoint (rightRegion live)
      rw [stack, right]
      exact stack_right c site
    · change (stackRegion live).Disjoint (constantRegion live)
      rw [stack, table]
      exact stack_table c
  · intro _
    rw [mVal, thinReg, limbs_octets viewEq.memory, e.memory, lhsBase]
    exact spec.lhs
  · rw [mVal, thinReg, limbs_octets viewEq.memory, e.memory, rhsBase]
    exact spec.rhs

theorem productInvocation_cpu {s t : CPU} (c : WrapperEntry s) (site : ProductSite)
    (ptr : Pointers s t) (memory : NativeMemory s t) (pc : t.pc = s.pc + BitVec.ofNat 64 site.startOffset)
    (spec : ProductOperands site s t) :
    (productInvocation c site ptr memory pc spec).cpu = productView site s.pc t := rfl

end Discv5.Imported.Secp256k1PointAffine.RISCV64
