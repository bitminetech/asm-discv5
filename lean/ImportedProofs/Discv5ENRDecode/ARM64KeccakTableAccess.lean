import ImportedProofs.Discv5ENRDecode.ARM64KeccakEntryAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64
  (Execution TableAccess RoundAccess OutsideFrameWords roundCode roundInstruction loadsConstant
    readsValid checkTableOrder roundInstruction_frame roundInstruction_exec ConstantAccess
    readWord checkedOrder)
open Crypto.Keccak256 (Location Assignment runWords replace)

private theorem translatedLength {code : List Instr} {ops : List (List Assignment)}
    (translated : code.mapM roundInstruction = some ops) : code.length = ops.length := by
  induction code generalizing ops with
  | nil => simpa using congrArg List.length (Option.some.inj translated)
  | cons op rest ih =>
      cases head : roundInstruction op <;> cases tail : rest.mapM roundInstruction <;>
        simp [List.mapM_cons, head, tail, pure] at translated
      subst ops
      simp [ih tail]

private theorem keepsTable (constant : UInt64) (initial : Location → UInt64)
    (ops : List Assignment) (keep : ops.all (fun op => decide (op.destination ≠ .register 6)) = true) :
    runWords constant ops initial (.register 6) = initial (.register 6) := by
  induction ops generalizing initial with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at keep
      change runWords constant rest (replace initial op.destination (op.term.eval initial constant))
        (.register 6) = _
      rw [ih _ keep.2]
      simp [replace, Ne.symm (of_decide_eq_true keep.1)]

private def readsTableAtX6 : Instr → Bool
  | .ldr .W64 .X64 false _ (.PostIndex (.gpr reg) offset) => reg == 6#5 && offset == 8#64
  | _ => false

private theorem exactReadSites :
    (roundCode.map (·.all fun op => externalRoundLoad op == (loadsConstant op && readsTableAtX6 op))).getD
      false = true := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 10000000 in
  decide +kernel

set_option linter.unusedSimpArgs false in
private theorem tableReads {op : Instr} (target : readsTableAtX6 op = true) (s : State) :
    (observationAccesses (instructionObservation op s)).reads =
      (keccakFrameSpan 0 8).map (s.readReg64 .x6 + ·) := by
  cases op <;> try simp [readsTableAtX6] at target
  case ldr w z signed dst mode =>
    cases w <;> cases z <;> cases signed <;> cases mode <;> try simp [readsTableAtX6] at target
    rename_i reg offset
    cases reg <;> simp [readsTableAtX6] at target
    obtain ⟨rfl, rfl⟩ := target
    rfl

private theorem zipFirstMember {α β : Type} {a : List α} {b : List β} {p : α × β}
    (member : p ∈ a.zip b) : p.1 ∈ a := by
  induction a generalizing b with
  | nil => simp at member
  | cons x rest ih =>
      cases b with
      | nil => simp at member
      | cons y tail =>
          change p ∈ (x, y) :: rest.zip tail at member
          rcases List.mem_cons.mp member with rfl | later
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih later)

private theorem tablePath {base : BitVec 64} {cpu out : State} {code : List Instr}
    {events : List InstructionObservation} (path : Execution base cpu code events out)
    {constant : UInt64} {ops : List (List Assignment)}
    (translated : code.mapM roundInstruction = some ops)
    (order : checkTableOrder (code.zip ops) = true)
    (sites : code.all (fun op => externalRoundLoad op == (loadsConstant op && readsTableAtX6 op)) = true)
    (access : RoundAccess cpu)
    (table : code.any loadsConstant = true → TableAccess cpu constant) :
    ∀ pair ∈ code.zip events, externalRoundLoad pair.1 = true →
      ∀ a ∈ (observationAccesses pair.2).reads, a ∈ ((keccakFrameSpan 0 8).map (cpu.readReg64 .x6 + ·)) := by
  induction path generalizing ops with
  | nil => simp
  | @step s last op rest trace running fetched tail ih =>
      cases first : roundInstruction op with
      | none => simp [List.mapM_cons, first] at translated
      | some head =>
        cases later : rest.mapM roundInstruction with
        | none => simp [List.mapM_cons, first, later] at translated
        | some body =>
          have shape : head :: body = ops := by
            simpa [List.mapM_cons, first, later, pure] using translated
          subst ops
          simp only [List.zip_cons_cons, checkTableOrder, Bool.and_eq_true] at order
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at sites
          have here : ConstantAccess s constant op := by
            intro requested
            have available := table (by simp [requested])
            exact ⟨available.read, available.value⟩
          have frame := roundInstruction_frame s access constant here first
          have pointer (needed : rest.any loadsConstant = true) :
              (execInstWithSvc noSyscalls op s).readReg64 .x6 = s.readReg64 .x6 := by
            have choose : (rest.zip body).any (loadsConstant ∘ Prod.fst) = true := by
              rw [← List.any_map, List.map_fst_zip (Nat.le_of_eq (translatedLength later))]
              exact needed
            rw [if_pos choose] at order
            have effect := roundInstruction_exec s access constant here first
              (loc := .register 6) (by decide)
            rw [keepsTable _ _ _ order.1] at effect
            exact congrArg UInt64.toBitVec effect
          have next (needed : rest.any loadsConstant = true) :
              TableAccess (execInstWithSvc noSyscalls op s) constant := by
            have ready := table (by simp [needed])
            have keep (k : Fin 8) :
                (execInstWithSvc noSyscalls op s).mem.cells (s.readReg64 .x6 + BitVec.ofNat 64 k.val) =
                  s.mem.cells (s.readReg64 .x6 + BitVec.ofNat 64 k.val) :=
              frame.outside _ (ready.outside k)
            refine ⟨?_, ?_, ?_⟩
            · rw [pointer needed, canRead_cells_eq _ _ _ _ (fun k bound => keep ⟨k, bound⟩)]
              exact ready.read
            · rw [pointer needed, Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ keep]
              exact ready.value
            · rw [pointer needed, frame.stack]
              exact ready.outside
          intro pair member external a read
          rcases List.mem_cons.mp member with rfl | future
          · have exactSite := sites.1.symm.trans external
            simp only [Bool.and_eq_true] at exactSite
            rwa [tableReads exactSite.2 s] at read
          · have found : rest.any loadsConstant = true := by
              apply List.any_eq_true.mpr
              have listed := zipFirstMember future
              have label := (beq_iff_eq.mp (List.all_eq_true.mp sites.2 pair.1 listed)).symm.trans external
              simp only [Bool.and_eq_true] at label
              exact ⟨pair.1, listed, label.1⟩
            have tracked := ih later order.2 sites.2 frame.access next pair future external a read
            rwa [pointer found] at tracked

theorem keccakRoundTableReads {base : BitVec 64} {cpu out : State} {code : List Instr}
    {events : List InstructionObservation} (path : Execution base cpu code events out)
    (identified : roundCode = some code) {constant : UInt64}
    (access : RoundAccess cpu) (table : TableAccess cpu constant) :
    ∀ pair ∈ code.zip events, externalRoundLoad pair.1 = true →
      ∀ a ∈ (observationAccesses pair.2).reads, a ∈ ((keccakFrameSpan 0 8).map (cpu.readReg64 .x6 + ·)) := by
  have order := checkedOrder
  have sites := exactReadSites
  rw [identified] at order sites
  cases translated : code.mapM roundInstruction with
  | none => simp [translated, bind] at order
  | some ops =>
      simp [translated, bind, pure] at order
      exact tablePath path translated order.1 sites access (fun _ => table)

end Discv5.ENRDecode.ARM64
