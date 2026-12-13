import ImportedProofs.Secp256k1LiftX.RISCV64.StackSteps

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Images Loaded checkFragment fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_lift lift)
open Crypto.P256.ModPow.RISCV64
  (Invocation Image imagesAt ProductSite prepare productTrace cycleTrace cycle products gate bitTaken
    examineBit skip latch runRounds loopTrace ReplayResources RoundReady cycle_effect products_effect gate_effect
    Pointers gate_run)

private theorem power_route {initial x : CPU} {r : Image} {op : Op}
    (fetched : (imagesAt (powBase initial.pc)).fetch r x = some op) :
    ∃ label, (images initial.pc).fetch label x = some op := by
  cases r
  · exact ⟨.power, fetched⟩
  · refine ⟨.multiply, ?_⟩
    unfold Images.fetch
    rw [← power_uses_multiply]
    exact fetched

private theorem power_unique {initial : CPU} (c : EntryResources initial) {x : CPU} {a b : Image} {f g : Op}
    (first : (imagesAt (powBase initial.pc)).fetch a x = some f)
    (second : (imagesAt (powBase initial.pc)).fetch b x = some g) : f = g := by
  obtain ⟨_, fa⟩ := power_route first
  obtain ⟨_, fb⟩ := power_route second
  exact unique_instruction c fa fb

private def mulCode : List Op := Crypto.P256.ModMul.RISCV64.program.map lift

set_option maxRecDepth 30000 in
private theorem multiply_checked (base : Addr) :
    checkFragment (imagesAt base) .multiply 0 mulCode = true := by
  have same (offset : Nat) (ops : List Op) :
      checkFragment (imagesAt base) .multiply offset ops = checkFragment (imagesAt 0) .multiply offset ops := by
    induction ops generalizing offset with
    | nil => rfl
    | cons op tail ih =>
      rw [checkFragment, checkFragment, ih]
      rfl
  rw [same]
  decide +kernel

attribute [local irreducible] ProductSite.out

set_option maxRecDepth 30000 in
private theorem product_stack {initial s : CPU} (c : EntryResources initial)
    (site : ProductSite) (resources : ReplayResources (powBase initial.pc) s)
    (pc : s.pc = powBase initial.pc + BitVec.ofNat 64 site.offset)
    (sp : s.reg 2 = initial.reg 2 - 480#64) :
    StackReplay (imagesAt (powBase initial.pc)) (initial.reg 2) s (site.trace s) (site.out s) := by
  let base := powBase initial.pc
  let pre := prepare site.isSquare ++ [site.instruction]
  let entered := site.callee s
  have ran := site.linked pc resources.code (resources.execute .power) (resources.execute .multiply)
    (resources.area.child site pc)
  have shape : site.trace s = observations pre s ++ observations mulCode entered := by
    unfold ProductSite.trace
    rw [show mulCode = Crypto.P256.ModMul.RISCV64.program.map lift from rfl, observations_lift]
  rw [shape] at ran ⊢
  have setup : checkFragment (imagesAt base) .power site.offset pre = true := site.prepare_checked
  have safe : scanStack pre 480#64 = some 480#64 := by cases site <;> decide +kernel
  obtain ⟨path, inStack, rest, code⟩ := stack_fragment_prefix setup pc resources.code safe sp ran (power_unique c)
  have childStart : entered.pc = (imagesAt base).address .multiply + BitVec.ofNat 64 0 := by
    simpa [imagesAt, base] using (site.enters s base pc).1
  have childSafe : scanStack mulCode 480#64 = some 480#64 := by decide +kernel
  exact path.append (stack_fragment (multiply_checked base) childStart code childSafe inStack rest (power_unique c)).1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cycle_stack {initial s : CPU} (c : EntryResources initial)
    (resources : ReplayResources (powBase initial.pc) s) (i : Fin 256)
    (pc : s.pc = powBase initial.pc + 86#64) (counter : s.reg 20 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) (sp : s.reg 2 = initial.reg 2 - 480#64) :
    StackReplay (imagesAt (powBase initial.pc)) (initial.reg 2) s (cycleTrace s) (cycle s) := by
  let base := powBase initial.pc
  let squared := ProductSite.square.out s
  let tested := gate squared
  have even : base.toNat % 2 = 0 := (resources.execute .power).align
  have squaredResult := ProductSite.square.product_effect pc ready (ProductSite.square.aligned_return even pc)
  have sq := ProductSite.square.linked pc resources.code (resources.execute .power) (resources.execute .multiply)
    (resources.area.child .square pc)
  have squareSafe := product_stack c .square resources pc sp
  have afterSquare := resources.advance squaredResult.pointers sq
  have gatePC : squared.pc = base + 98#64 := by rw [squaredResult.pc, pc, BitVec.add_assoc]; rfl
  have index := squaredResult.counter.trans counter
  have testRun := fragment_replay Crypto.P256.ModPow.RISCV64.gate_checked gatePC afterSquare.code (afterSquare.execute .power)
    (Crypto.P256.ModPow.RISCV64.gate_grants afterSquare.area i index)
  have testStack := stack_fragment Crypto.P256.ModPow.RISCV64.gate_checked gatePC afterSquare.code
    (show scanStack (examineBit ++ [skip]) 480#64 = some 480#64 by decide +kernel)
    (squaredResult.stack.trans sp) testRun (power_unique c)
  have testedPath : StackReplay (imagesAt base) (initial.reg 2) squared (observations (examineBit ++ [skip]) squared) tested := by
    change StackReplay (imagesAt base) (initial.reg 2) squared _ (gate squared)
    rw [← gate_run]; exact testStack.1
  have testedReplay : Replay (imagesAt base) squared (observations (examineBit ++ [skip]) squared) tested := by
    change Replay (imagesAt base) squared _ (gate squared)
    rw [← gate_run]; exact testRun
  have productSafety : StackReplay (imagesAt base) (initial.reg 2) s (productTrace s) (products s) := by
    unfold productTrace products
    change StackReplay (imagesAt base) (initial.reg 2) s
      ((ProductSite.square.trace s ++ observations (examineBit ++ [skip]) squared) ++
        (if bitTaken squared then ProductSite.multiply.trace tested else []))
      (if bitTaken squared then ProductSite.multiply.out tested else tested)
    cases branch : bitTaken squared
    · simpa only [branch, Bool.false_eq_true, if_false, List.append_nil] using squareSafe.append testedPath
    · obtain ⟨edge, _, regs⟩ := gate_effect squared i index
      have ptr : Pointers squared tested := ⟨regs _ (by decide), regs _ (by decide), regs _ (by decide), regs _ (by decide)⟩
      have wanted : (squared.mem.read64 (Crypto.P256.ModPow.RISCV64.exponentAddress squared i)).getLsbD (i.val % 64) = true := by
        have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
        unfold bitTaken at branch
        rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at branch
        exact branch
      have site : tested.pc = base + BitVec.ofNat 64 ProductSite.multiply.offset := by
        rw [edge, if_pos wanted, gatePC, BitVec.add_assoc]
        rfl
      have next := afterSquare.advance ptr testedReplay
      have mul := product_stack c .multiply next site (ptr.stack.trans (squaredResult.stack.trans sp))
      simpa only [branch, if_pos rfl] using (squareSafe.append testedPath).append mul
  have effect := (products_effect even s i pc counter ready).1
  have front := Crypto.P256.ModPow.RISCV64.products_replay resources i pc counter ready
  have tailResources := resources.advance effect.pointers front
  have atLatch : (products s).pc = base + 134#64 := by rw [effect.pc, pc, BitVec.add_assoc]; rfl
  have last := fragment_replay Crypto.P256.ModPow.RISCV64.latch_checked atLatch tailResources.code
    (tailResources.execute .power) (show Crypto.X25519.Invert.RISCV64.DataGrants latch (products s) from
      ⟨rfl, rfl, trivial⟩)
  exact productSafety.append (stack_fragment Crypto.P256.ModPow.RISCV64.latch_checked atLatch tailResources.code
    (show scanStack latch 480#64 = some 480#64 by decide +kernel)
    (effect.pointers.stack.trans sp) last (power_unique c)).1

attribute [local irreducible] cycle cycleTrace in
private theorem loop_stack {initial : CPU} (c : EntryResources initial) (n : Nat) (s : CPU)
    (res : ReplayResources (powBase initial.pc) s)
    (fits : n ≤ 256) (pc : 0 < n → s.pc = powBase initial.pc + 86#64)
    (index : 0 < n → s.reg 20 = BitVec.ofNat 64 (n - 1))
    (ready : RoundReady s) (sp : s.reg 2 = initial.reg 2 - 480#64) :
    StackReplay (imagesAt (powBase initial.pc)) (initial.reg 2) s (loopTrace n s) (runRounds n s) := by
  induction n generalizing s with
  | zero => exact .nil ⟨480#64, rfl, sp⟩
  | succ n recurse =>
    let next := cycle s
    let i : Fin 256 := ⟨n, by omega⟩
    have here := pc (Nat.succ_pos n)
    have count := index (Nat.succ_pos n)
    have did := cycle_effect (res.execute .power).align s i here count ready
    have one := Crypto.P256.ModPow.RISCV64.cycle_replay res i here count ready
    have newPC (more : 0 < n) : next.pc = powBase initial.pc + 86#64 := by
      rw [show next.pc = _ from did.pc, if_pos more]
      exact here
    have newIndex (more : 0 < n) : next.reg 20 = BitVec.ofNat 64 (n - 1) :=
      did.index.trans (Crypto.P256.ModPow.next_index n more)
    exact (cycle_stack c res i here count ready sp).append
      (recurse next (res.advance did.pointers one) (by omega) newPC newIndex did.ready (did.pointers.stack.trans sp))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem power_stack {initial before : CPU} (c : EntryResources initial)
    (resources : PowerResources initial before) :
    StackReplay (imagesAt (powBase initial.pc)) (initial.reg 2) resources.invocation.cpu
      resources.invocation.trace resources.invocation.returned := by
  let invoke := resources.invocation
  have entry : EnteredChild .candidate initial.pc before (CallSite.candidate.entered before) :=
    CallSite.candidate.enters resources.site
  have sp : invoke.cpu.reg 2 = initial.reg 2 - 304#64 := entry.stack.trans resources.stacked
  have firstPC : invoke.cpu.pc = (imagesAt (powBase initial.pc)).address .power + BitVec.ofNat 64 0 := by
    rw [invoke.pc]
    exact (BitVec.add_zero _).symm
  have front := stack_fragment Crypto.P256.ModPow.RISCV64.entry_checked firstPC invoke.code
    (show scanStack Crypto.P256.ModPow.RISCV64.enter 304#64 = some 480#64 by decide +kernel)
    sp invoke.entry_path (power_unique c)
  have middle := loop_stack c 256 invoke.loopStart invoke.entry_resources (by decide)
    (fun _ => invoke.loop_begin) (fun _ => invoke.entered.index) invoke.ready_round front.2.1
  have prior := invoke.entry_path.append invoke.loop_path
  have last := fragment_replay Crypto.P256.ModPow.RISCV64.exit_checked invoke.loop_pc (prior.keeps_code invoke.code)
    (prior.keeps_exec (invoke.executable .power)) invoke.exit_grants
  have finalSP : invoke.loopEnd.reg 2 = initial.reg 2 - 480#64 :=
    invoke.loop_stack.trans (by rw [sp, BitVec.sub_sub]; rfl)
  have tail := stack_fragment Crypto.P256.ModPow.RISCV64.exit_checked invoke.loop_pc (prior.keeps_code invoke.code)
    (show scanStack Crypto.P256.ModPow.RISCV64.leave 480#64 = some 304#64 by decide +kernel)
    finalSP last (power_unique c)
  exact (front.1.append middle).append tail.1

set_option maxRecDepth 30000 in
theorem power_call_stack {initial before after : CPU} (c : EntryResources initial)
    (resources : PowerResources initial before)
    (ran : Replay (images initial.pc) before
      (observations CallSite.candidate.code before ++ resources.invocation.trace) after) :
    StackReplay (images initial.pc) (initial.reg 2) before
      (observations CallSite.candidate.code before ++ resources.invocation.trace) after := by
  have start : before.pc = (images initial.pc).address .lift +
      BitVec.ofNat 64 CallSite.candidate.startOffset := by
    simpa [images, Routine.offset] using resources.site
  obtain ⟨prefixPath, _, trace, _⟩ := stack_fragment_prefix (CallSite.candidate.code_checked initial.pc)
    start resources.ready.loaded (by decide +kernel : scanStack CallSite.candidate.code 304#64 = some 304#64)
    resources.stacked ran (unique_instruction c)
  have view : Discv5.Imported.Secp256k1PointAffine.RISCV64.OctetAgreement
      resources.invocation.cpu (CallSite.candidate.entered before) :=
    Discv5.Imported.Secp256k1PointAffine.RISCV64.view_octets _ _
  exact prefixPath.append ((power_stack c resources).transfer power_route view trace (unique_instruction c))


end Discv5.Imported.Secp256k1LiftX.RISCV64
