import Proofs.Discv5ShellSendARM64MacOSLoader

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same)
open Discv5.Bucket.ARM64 (savePair sp_aligned add_imm)

set_option maxRecDepth 6500

def helperIndex (base : Address) (name : Import) (u : State) : State :=
  (u.writeReg64 (.gpr 16) ((bindIndex name).zeroExtend 64)).setPC (sitePC (helperPC base name) 1)

def sharedHelper (base : Address) (name : Import) (u : State) : State :=
  (helperIndex base name u).setPC (commonPC base)

def helperTrace (base : Address) (name : Import) : List Observation :=
  [.ordinary ⟨sitePC (helperPC base name) 0, some (helperPC base name + 8, 4), none⟩,
   .ordinary ⟨sitePC (helperPC base name) 1, none, none⟩]

private theorem fixedByte {loader table socket act s u} (e : Entry loader table socket act s)
    (stable : MemoryFrame loader s u) {r : Region} (member : r ∈ fixedLoaderData s.pc) (i : Nat) (within : i < r.size) :
    u.mem.cells (r.base + BitVec.ofNat 64 i) = s.mem.cells (r.base + BitVec.ofNat 64 i) := by
  have valid := e.valid r (by
    simp only [fixedLoaderData, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp [loaderData])
  exact stable.1 _ (fixedLoaderOutside e (List.mem_append_right _ member)
    (Discv5.Bucket.ARM64.offset_in valid within))

theorem executeHelper {loader table socket act s u} (e : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import) (stable : MemoryFrame loader s u)
    (pc : u.pc = helperPC s.pc name) (live : u.status = .Running) :
    Replay env loader s.pc (continuation s) phase u (helperTrace s.pc name) [] phase (sharedHelper s.pc name u) := by
  have member : Region.mk (helperPC s.pc name) (4 * ((helperWords name).take 2).length) ∈ loaderCode s.pc := by
    cases name <;> simp [helperWords, loaderCode]
  have indexMem : u.mem.read32 (helperPC s.pc name + 8) = bindIndex name := by
    rw [read32_same _ (fun i hi => fixedByte e stable (r := ⟨helperPC s.pc name + 8, 4⟩)
      (by cases name <;> simp [fixedLoaderData]) i hi)]
    exact e.indexBound name
  have indexInstruction : (helperInstructions name)[0]! = .ldrLit .W32 false (.gpr 16) 8 := by cases name <;> rfl
  have execIndex : (program s.pc).evalInst (helperInstructions name)[0]! u = helperIndex s.pc name u := by
    rw [indexInstruction]
    change execLdrLit .W32 .W32 false (.gpr 16) 8 u = _
    unfold execLdrLit
    rw [pc]
    have readable := stable.2.2 _ _ (e.indexRead name)
    change (if !(u.mem.canRead (helperPC s.pc name + 8) 4) then _ else _) = _
    rw [readable]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change ((u.writeReg .W32 (.gpr 16) ((u.mem.read32 (helperPC s.pc name + 8)).zeroExtend 64)).setPC
      (u.pc + 4#64)) = _
    rw [pc, indexMem]
    simp [helperIndex, sitePC, State.writeReg]
  have branch : (program s.pc).evalInst (helperInstructions name)[1]! (helperIndex s.pc name u) =
      sharedHelper s.pc name u := by
    cases name
    · change (helperIndex s.pc .sendto u).setPC ((s.pc + 0x4b00#64 + 4#64) + (-0x154#64)) = _
      rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
      rfl
    · change (helperIndex s.pc .errno u).setPC ((s.pc + 0x49c8#64 + 4#64) + (-0x1c#64)) = _
      rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
      rfl
  have len : ((helperWords name).take 2).length = 2 := by cases name <;> rfl
  have p0 : u.pc = sitePC (helperPC s.pc name) 0 := by simpa [sitePC] using pc
  have x := retireLoader e env phase stable member (e.helper name) (helperDecoded name) ⟨0, by omega⟩ p0 live execIndex
  have y := retireLoader e env phase (u := helperIndex s.pc name u) stable member
    (e.helper name) (helperDecoded name) ⟨1, by omega⟩ rfl live branch
  change Replay env loader s.pc (continuation s) phase u [.ordinary (observe (helperInstructions name)[0]! u)] [] phase _ at x
  rw [indexInstruction] at x
  change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, some (u.pc + 8, 4), none⟩] [] phase _ at x
  rw [pc] at x
  have branchInstruction : (helperInstructions name)[1]! = .b (if name = .sendto then -0x154 else -0x1c) := by
    cases name <;> rfl
  change Replay env loader s.pc (continuation s) phase (helperIndex s.pc name u)
    [.ordinary (observe (helperInstructions name)[1]! (helperIndex s.pc name u))] [] phase _ at y
  rw [branchInstruction] at y
  have obs : observe (.b (if name = .sendto then -0x154 else -0x1c)) (helperIndex s.pc name u) =
    ⟨sitePC (helperPC s.pc name) 1, none, none⟩ := by cases name <;> rfl
  rw [obs] at y
  simpa only [helperTrace, sitePC, Nat.mul_zero, BitVec.add_zero] using x.append y

def cookiePage (base : Address) (u : State) : State :=
  (u.writeReg64 (.gpr 17) (page (commonPC base) + 0x9000)).setPC (sitePC (commonPC base) 1)

def cookieReady (base : Address) (u : State) : State :=
  ((cookiePage base u).writeReg64 (.gpr 17) (loaderCookie base)).setPC (sitePC (commonPC base) 2)

def helperSaved (s u : State) : State :=
  ((savePair (cookieReady s.pc u) (helperStack s).base (.gpr 16) (.gpr 17)).writeReg64 .sp
    (helperStack s).base).setPC (sitePC (commonPC s.pc) 3)

def binderPage (s u : State) : State :=
  ((helperSaved s u).writeReg64 (.gpr 16) (page (sitePC (commonPC s.pc) 3) + 0x5000)).setPC (sitePC (commonPC s.pc) 4)

def binderPointer (loader : Loader) (s u : State) : State :=
  ((binderPage s u).writeReg64 (.gpr 16) loader.binder).setPC (sitePC (commonPC s.pc) 5)

def atBinder (loader : Loader) (s u : State) : State := (binderPointer loader s u).setPC loader.binder

def commonTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC (commonPC s.pc) 0, none, none⟩,
   .ordinary ⟨sitePC (commonPC s.pc) 1, none, none⟩,
   .ordinary ⟨sitePC (commonPC s.pc) 2, none, some ((helperStack s).base, 16)⟩,
   .ordinary ⟨sitePC (commonPC s.pc) 3, none, none⟩,
   .ordinary ⟨sitePC (commonPC s.pc) 4, some (binderSlot s.pc, 8), none⟩,
   .ordinary ⟨sitePC (commonPC s.pc) 5, none, none⟩]

theorem helperFrame {loader table socket act s u} (entry : Entry loader table socket act s)
    (stable : MemoryFrame loader s u) (name : Import) (unresolved : loader.binding name = .unresolved) :
    MemoryFrame loader s (helperSaved s u) := by
  have valid := entry.valid (helperStack s) (by simp)
  have first := frame_write stable (helperStack s).base (u.readReg64 (.gpr 16)) (fun i hi => .inr (.inl
    ⟨⟨name, unresolved⟩, Discv5.Bucket.ARM64.offset_in valid (show i < 16 by omega)⟩))
  have second := frame_write first ((helperStack s).base + 8#64) (loaderCookie s.pc) (fun i hi => .inr (.inl
    ⟨⟨name, unresolved⟩, offset_span valid (off := 8) (width := 8) (by change 16 ≤ 16; decide) i hi⟩))
  exact second

private theorem pushArgs (base : Address) (u : State) (p : Address)
    (align : u.spAligned = true) (address : u.sp + (-16#64) = p)
    (first : u.mem.canWrite p 8 = true) (second : u.mem.canWrite (p + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16))) u =
      ((savePair u p (.gpr 16) (.gpr 17)).writeReg64 .sp p).advancePC := by
  subst p
  change (if !u.spAligned then _ else _) = _
  rw [align]
  change (if !(u.mem.canWrite (u.sp + (-16#64)) 8 && u.mem.canWrite (u.sp + (-16#64) + 8) 8)
    then _ else _) = _
  rw [first, second]
  rfl

theorem executeCommon {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (stable : MemoryFrame loader s u)
    (name : Import) (unresolved : loader.binding name = .unresolved)
    (pc : u.pc = commonPC s.pc) (sp : u.sp = (frame s).base) (live : u.status = .Running) :
    Replay env loader s.pc (continuation s) phase u (commonTrace s) [] phase (atBinder loader s u) := by
  have mem : MemoryFrame loader s (helperSaved s u) := helperFrame entry stable name unresolved
  have member : Region.mk (commonPC s.pc) (4 * commonWords.length) ∈ loaderCode s.pc := by simp [loaderCode, commonWords]
  have p0 : u.pc = sitePC (commonPC s.pc) 0 := by simpa [sitePC] using pc
  have enter : (program s.pc).evalInst commonInstructions[0]! u = cookiePage s.pc u := by
    change ((u.writeReg64 (.gpr 17) (page u.pc + 0x9000)).setPC (u.pc + 4#64)) = _
    rw [pc]
    rfl
  have offset : (program s.pc).evalInst commonInstructions[1]! (cookiePage s.pc u) = cookieReady s.pc u := by
    have add : (program s.pc).evalInst commonInstructions[1]! (cookiePage s.pc u) = _ :=
      add_imm s.pc (cookiePage s.pc u) (.gpr 17) (.gpr 17) 0x110
    rw [add]
    change (((cookiePage s.pc u).writeReg64 (.gpr 17) (loaderCookie s.pc)).setPC
      (sitePC (commonPC s.pc) 1 + 4#64)) = _
    rw [show sitePC (commonPC s.pc) 1 + 4#64 = sitePC (commonPC s.pc) 2 from site_advance _ _]
    rfl
  have access := entry.helperWrite name unresolved
  have lo := write_permission stable access (off := 0) (width := 8) (by change 8 ≤ 16; decide)
  have hi := write_permission stable access (off := 8) (width := 8) (by change 16 ≤ 16; decide)
  have first : u.mem.canWrite (helperStack s).base 8 = true := by simpa only [BitVec.add_zero] using lo
  have align : (cookieReady s.pc u).spAligned = true := by
    apply sp_aligned
    change u.sp.toNat % 16 = 0
    rw [sp]
    exact frame_aligned entry
  have address : (cookieReady s.pc u).sp + (-16#64) = (helperStack s).base := by
    change u.sp + (-16#64) = _
    rw [sp]
    change (s.sp - 192#64) + (-16#64) = s.sp - 208#64
    bv_omega
  have pushed : (program s.pc).evalInst commonInstructions[2]! (cookieReady s.pc u) = helperSaved s u := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16))) _ = _
    rw [pushArgs s.pc (cookieReady s.pc u) (helperStack s).base align address first hi]
    change (((savePair _ _ _ _).writeReg64 .sp _).setPC (sitePC (commonPC s.pc) 2 + 4#64)) = _
    rw [show sitePC (commonPC s.pc) 2 + 4#64 = sitePC (commonPC s.pc) 3 from site_advance _ _]
    rfl
  have basePage : (program s.pc).evalInst commonInstructions[3]! (helperSaved s u) = binderPage s u := by
    change (((helperSaved s u).writeReg64 (.gpr 16) (page (sitePC (commonPC s.pc) 3) + 0x5000)).setPC
      (sitePC (commonPC s.pc) 3 + 4#64)) = _
    rw [show sitePC (commonPC s.pc) 3 + 4#64 = sitePC (commonPC s.pc) 4 from site_advance _ _]
    rfl
  have ptrEq : (binderPage s u).readReg64 (.gpr 16) + 0x28 = binderSlot s.pc := by
    change (page (sitePC (commonPC s.pc) 3) + 0x5000) + 0x28 = _
    unfold binderSlot
    rfl
  have binderMem : (binderPage s u).mem = (helperSaved s u).mem := by
    simp only [binderPage, State.setPC, State.writeReg64]
  have memAfterPage : MemoryFrame loader s (binderPage s u) := by
    unfold MemoryFrame at mem ⊢
    rw [binderMem]
    exact mem
  have read : (binderPage s u).mem.canRead ((binderPage s u).readReg64 (.gpr 16) + 0x28) 8 = true := by
    rw [ptrEq, binderMem]
    exact mem.2.2 _ _ entry.binderRead
  have binding : (binderPage s u).mem.read64 (binderSlot s.pc) = loader.binder := by
    rw [binderMem, read64_same _ (fun i hi => fixedByte entry mem (r := ⟨binderSlot s.pc,8⟩)
      (by simp [fixedLoaderData]) i hi)]
    exact entry.binderBound
  have pointer : (program s.pc).evalInst commonInstructions[4]! (binderPage s u) = binderPointer loader s u := by
    have step : (program s.pc).evalInst commonInstructions[4]! (binderPage s u) = _ :=
      Discv5.IPLAN.ARM64.ldr64_effect s.pc (binderPage s u) 16 16 0x28 read
    rw [step]
    rw [ptrEq]
    change (((binderPage s u).writeReg64 (.gpr 16) ((binderPage s u).mem.read64 (binderSlot s.pc))).setPC
      (sitePC (commonPC s.pc) 4 + 4#64)) = _
    rw [binding, show sitePC (commonPC s.pc) 4 + 4#64 = sitePC (commonPC s.pc) 5 from site_advance _ _]
    rfl
  have transfer : (program s.pc).evalInst commonInstructions[5]! (binderPointer loader s u) =
      atBinder loader s u := rfl
  have a := retireLoader entry env phase stable member entry.common commonDecoded ⟨0, by decide⟩ p0 live enter
  have b := retireLoader entry env phase (u := cookiePage s.pc u) stable member entry.common commonDecoded ⟨1, by decide⟩ rfl live offset
  have c := retireLoader entry env phase (u := cookieReady s.pc u) stable member entry.common commonDecoded ⟨2, by decide⟩ rfl live pushed
  have d := retireLoader entry env phase (u := helperSaved s u) mem member entry.common commonDecoded ⟨3, by decide⟩ rfl live basePage
  have f := retireLoader entry env phase (u := binderPage s u) memAfterPage member entry.common commonDecoded ⟨4, by decide⟩ rfl live pointer
  have memAfterPointer : MemoryFrame loader s (binderPointer loader s u) := by
    unfold MemoryFrame at memAfterPage ⊢
    rw [show (binderPointer loader s u).mem = (binderPage s u).mem from by simp only [binderPointer, State.setPC, State.writeReg64]]
    exact memAfterPage
  have g := retireLoader entry env phase (u := binderPointer loader s u) memAfterPointer member entry.common commonDecoded ⟨5, by decide⟩ rfl live transfer
  change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, none, none⟩] [] phase _ at a
  rw [p0] at a
  change Replay env loader s.pc (continuation s) phase (cookieReady s.pc u)
    [.ordinary ⟨sitePC (commonPC s.pc) 2, none, some (u.sp + (-16#64), 16)⟩] [] phase _ at c
  have sp' : u.sp + (-16#64) = (helperStack s).base := address
  rw [sp'] at c
  exact a.append (b.append (c.append (d.append (f.append g))))

end Discv5.ShellSend.ARM64.MacOS
