import Proofs.Discv5ShellCloseARM64MacOSStub

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (sitePC site_succ saved)
open Discv5.Bucket.ARM64 (add_imm savePair sp_aligned read64_write64 read64_write64_disjoint)
open Discv5.ShellSockaddr.ARM64 (Within)

set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

def cookiePage (loader : Loader) (s : State) : State :=
  ((sharedHelper loader s).writeReg64 (.gpr 17) (imagePage (commonPC s.pc) + 0x9000)).setPC
    (sitePC (commonPC s.pc) 1)

def cookieReady (loader : Loader) (s : State) : State :=
  ((cookiePage loader s).writeReg64 (.gpr 17) (loaderCookie s.pc)).setPC (sitePC (commonPC s.pc) 2)

def helperSaved (loader : Loader) (s : State) : State :=
  ((savePair (cookieReady loader s) (frame s).base (.gpr 16) (.gpr 17)).writeReg64 .sp (frame s).base).setPC
    (sitePC (commonPC s.pc) 3)

def binderPage (loader : Loader) (s : State) : State :=
  ((helperSaved loader s).writeReg64 (.gpr 16) (imagePage (sitePC (commonPC s.pc) 3) + 0x5000)).setPC
    (sitePC (commonPC s.pc) 4)

def binderPointer (loader : Loader) (s : State) : State :=
  ((binderPage loader s).writeReg64 (.gpr 16) loader.binderAPI).setPC (sitePC (commonPC s.pc) 5)

def atBinder (loader : Loader) (s : State) : State := (binderPointer loader s).setPC loader.binderAPI

def commonTrace (loader : Loader) (s : State) : List Observation :=
  [observe (sharedHelper loader s) commonInstructions[0]!,
   observe (cookiePage loader s) commonInstructions[1]!,
   observe (cookieReady loader s) commonInstructions[2]!,
   observe (helperSaved loader s) commonInstructions[3]!,
   observe (binderPage loader s) commonInstructions[4]!,
   observe (binderPointer loader s) commonInstructions[5]!]

private theorem setPC_mem (u : State) (p : Address) : (u.setPC p).mem = u.mem := rfl
private theorem writeReg_mem (u : State) (w : Width) (r : Reg) (v : Address) :
    (u.writeReg w r v).mem = u.mem := by cases w <;> rfl
private theorem writeReg64_mem (u : State) (r : Reg) (v : Address) :
    (u.writeReg64 r v).mem = u.mem := rfl
private theorem flags_mem (u : State) (f : PState) : (u.setPState f).mem = u.mem := rfl

private theorem held_mem_step (s : State) : (held s).mem = ((saved s 4)).mem := by
  unfold held
  rw [setPC_mem, writeReg64_mem]

private theorem loaded_mem_step (s : State) : (loaded s).mem = (held s).mem := by
  unfold loaded
  rw [setPC_mem, writeReg64_mem]

private theorem markedFlags_mem_step (s : State) : (markedFlags s).mem = (loaded s).mem := by
  unfold markedFlags
  rw [setPC_mem, flags_mem]

private theorem selected_mem_step (s : State) : (selected s).mem = (markedFlags s).mem := by
  unfold selected
  rw [setPC_mem]

private theorem atStub_mem_step (s : State) : (atStub s).mem = (selected s).mem := by
  unfold atStub
  rw [setPC_mem, writeReg64_mem]

private theorem stubPage_mem_step (s : State) : (stubPage s).mem = (atStub s).mem := by
  unfold stubPage stubPageFrom
  rw [setPC_mem, writeReg64_mem]

theorem stubPage_mem (s : State) : (stubPage s).mem = (saved s 4).mem :=
  (stubPage_mem_step s).trans ((atStub_mem_step s).trans ((selected_mem_step s).trans
    ((markedFlags_mem_step s).trans ((loaded_mem_step s).trans (held_mem_step s)))))

private theorem stubPointer_mem_step (loader : Loader) (s : State) : (stubPointer loader s).mem = (stubPage s).mem := by
  unfold stubPointer stubPointerFrom
  rw [setPC_mem, writeReg64_mem]

private theorem afterStub_mem_step (loader : Loader) (s : State) : (afterStub loader s).mem = (stubPointer loader s).mem := by
  unfold afterStub afterStubFrom
  rw [setPC_mem]

private theorem helperEntry_mem_step (loader : Loader) (s : State) : (helperEntry loader s).mem = (afterStub loader s).mem := by
  unfold helperEntry
  rw [setPC_mem]

private theorem helperIndex_mem_step (loader : Loader) (s : State) : (helperIndex loader s).mem = (helperEntry loader s).mem := by
  unfold helperIndex
  rw [setPC_mem, writeReg_mem]

private theorem sharedHelper_mem_step (loader : Loader) (s : State) : (sharedHelper loader s).mem = (helperIndex loader s).mem := by
  unfold sharedHelper
  rw [setPC_mem]

private theorem cookiePage_mem_step (loader : Loader) (s : State) : (cookiePage loader s).mem = (sharedHelper loader s).mem := by
  unfold cookiePage
  rw [setPC_mem, writeReg64_mem]

private theorem cookieReady_mem_step (loader : Loader) (s : State) : (cookieReady loader s).mem = (cookiePage loader s).mem := by
  unfold cookieReady
  rw [setPC_mem, writeReg64_mem]

private theorem cookieReady_mem (loader : Loader) (s : State) :
    (cookieReady loader s).mem = (saved s 4).mem :=
  (cookieReady_mem_step loader s) |>.trans
    (cookiePage_mem_step loader s) |>.trans
    (sharedHelper_mem_step loader s) |>.trans
    (helperIndex_mem_step loader s) |>.trans
    (helperEntry_mem_step loader s) |>.trans
    (afterStub_mem_step loader s) |>.trans
    (stubPointer_mem_step loader s) |>.trans
    (stubPage_mem_step s) |>.trans
    (atStub_mem_step s) |>.trans
    (selected_mem_step s) |>.trans
    (markedFlags_mem_step s) |>.trans
    (loaded_mem_step s) |>.trans
    (held_mem_step s)

private theorem beforeHelperWrites {loader : Loader} {s : State} :
    Writes [frame s] s.mem (cookieReady loader s).mem := by
  rw [cookieReady_mem]
  exact savedWrites s 4 (by decide)

theorem helperFrameWrites (loader : Loader) (s : State) :
    Writes [frame s] s.mem (helperSaved loader s).mem := by
  let current := cookieReady loader s
  have first : Writes [frame s] current.mem
      (current.mem.write64 (frame s).base (current.readReg64 (.gpr 16))) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      writeStack_writes s current.mem 0 (current.readReg64 (.gpr 16)) (by decide)
  have second := writeStack_writes s
    (current.mem.write64 (frame s).base (current.readReg64 (.gpr 16))) 8 (current.readReg64 (.gpr 17)) (by decide)
  exact beforeHelperWrites.trans (first.trans second)

private theorem pushEffect (base : Address) (u : State) (p : Address)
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

private theorem helper_push {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) :
    (program s.pc).evalInst commonInstructions[2]! (cookieReady loader s) = helperSaved loader s := by
  let u := cookieReady loader s
  have first : u.mem.canWrite (frame s).base 8 = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      stackWritable entry (m := u.mem) beforeHelperWrites.2.1 (off := 0) (width := 8) (by decide)
  have second : u.mem.canWrite ((frame s).base + 8) 8 = true :=
    stackWritable entry beforeHelperWrites.2.1 (off := 8) (width := 8) (by decide)
  have align : u.spAligned = true := sp_aligned (saveAligned entry)
  have address : u.sp + (-16#64) = (frame s).base := by
    change s.sp - 64#64 + (-16#64) = s.sp - 80#64
    bv_omega
  have enc : commonInstructions[2]! = .stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16)) := rfl
  rw [enc, pushEffect s.pc u (frame s).base align address first second]
  change ((savePair u (frame s).base (.gpr 16) (.gpr 17)).writeReg64 .sp (frame s).base).setPC
    (sitePC (commonPC s.pc) 2 + 4#64) = _
  rw [site_succ]
  rfl

private theorem binderPageMem (loader : Loader) (s : State) :
    (binderPage loader s).mem = (helperSaved loader s).mem := by
  unfold binderPage State.setPC State.writeReg64
  rfl

private theorem registerPC_mem (u : State) (r : Reg) (v pc : Address) :
    ((u.writeReg64 r v).setPC pc).mem = u.mem := rfl

private theorem registerPC_status (u : State) (r : Reg) (v pc : Address) :
    ((u.writeReg64 r v).setPC pc).status = u.status := rfl

private theorem evalBinderPage (base : Address) (u : State) :
    (program base).evalInst commonInstructions[3]! u =
      (u.writeReg64 (.gpr 16) (imagePage u.pc + 0x5000)).advancePC := rfl


theorem executeCommon {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (sharedHelper loader s) (commonTrace loader s)
      (atBinder loader s) := by
  have early : Writes [frame s] s.mem (cookieReady loader s).mem := beforeHelperWrites
  have late := helperFrameWrites loader s
  have member : Region.mk (commonPC s.pc) (4 * commonWords.length) ∈ codeRegions s.pc :=
    by simp [codeRegions, commonWords]
  have loadCookie : (program s.pc).evalInst commonInstructions[1]! (cookiePage loader s) =
      cookieReady loader s := by
    let u := cookiePage loader s
    have adds : (program s.pc).evalInst commonInstructions[1]! u = _ :=
      add_imm s.pc u (.gpr 17) (.gpr 17) 0x108
    rw [adds]
    change (u.writeReg64 (.gpr 17) (imagePage (commonPC s.pc) + 0x9000 + 0x108)).setPC
      (sitePC (commonPC s.pc) 1 + 4#64) = _
    rw [BitVec.add_assoc, site_succ]
    rfl
  have binderAddress : (binderPage loader s).readReg64 (.gpr 16) + 0x38 = binderSlot s.pc := by
    change imagePage (sitePC (commonPC s.pc) 3) + 0x5000 + 0x38 = _
    rw [BitVec.add_assoc]
    rfl
  have lock : (binderPage loader s).mem.canRead ((binderPage loader s).readReg64 (.gpr 16) + 0x38) 8 = true := by
    rw [binderAddress]
    rw [binderPageMem]
    exact late.2.2 (binderSlot s.pc) 8 entry.binderRead
  have loadPointer : (program s.pc).evalInst commonInstructions[4]! (binderPage loader s) =
      binderPointer loader s := by
    let u := binderPage loader s
    have effect : (program s.pc).evalInst commonInstructions[4]! u =
        (u.writeReg64 (.gpr 16) (u.mem.read64 (u.readReg64 (.gpr 16) + 0x38))).advancePC :=
      Discv5.IPLAN.ARM64.ldr64_effect s.pc u 16 16 0x38 lock
    rw [effect]
    change (u.writeReg64 (.gpr 16) (u.mem.read64 (u.readReg64 (.gpr 16) + 0x38))).advancePC = _
    rw [show u.readReg64 (.gpr 16) + 0x38 = binderSlot s.pc from binderAddress]
    rw [show u.mem = (helperSaved loader s).mem from binderPageMem loader s]
    change ((binderPage loader s).writeReg64 (.gpr 16) ((helperSaved loader s).mem.read64 (binderSlot s.pc))).setPC
      (sitePC (commonPC s.pc) 4 + 4#64) = _
    rw [unchanged_data64 entry late _ (by simp [loaderData]), entry.binderBound, site_succ]
    rfl
  have earlyHelper : Writes [frame s] s.mem (sharedHelper loader s).mem := by
    have same : (cookieReady loader s).mem = (sharedHelper loader s).mem := by
      exact (cookieReady_mem_step loader s).trans (cookiePage_mem_step loader s)
    exact same ▸ early
  have earlyCookie : Writes [frame s] s.mem (cookiePage loader s).mem := by
    have same : (cookieReady loader s).mem = (cookiePage loader s).mem := by
      exact cookieReady_mem_step loader s
    exact same ▸ early
  have one := executeCode (regs := regs) (c := c) (u := sharedHelper loader s) entry earlyHelper member
    entry.common common_decoded ⟨0,by decide⟩ (by simp [sharedHelper, sitePC, State.setPC]) entry.running
    (show (program s.pc).evalInst commonInstructions[0]! (sharedHelper loader s) = cookiePage loader s from rfl)
  have two := executeCode (regs := regs) (c := c) (u := cookiePage loader s) entry earlyCookie member
    entry.common common_decoded ⟨1,by decide⟩ rfl entry.running loadCookie
  have three := executeCode (regs := regs) (c := c) (u := cookieReady loader s) entry early member
    entry.common common_decoded ⟨2,by decide⟩ rfl entry.running (helper_push entry)
  have page : (program s.pc).evalInst commonInstructions[3]! (helperSaved loader s) = binderPage loader s := by
    rw [evalBinderPage]
    change ((helperSaved loader s).writeReg64 (.gpr 16) (imagePage (sitePC (commonPC s.pc) 3) + 0x5000)).setPC
      (sitePC (commonPC s.pc) 3 + 4#64) = _
    rw [site_succ]
    rfl
  have four := executeCode (regs := regs) (c := c) (u := helperSaved loader s) entry late member
    entry.common common_decoded ⟨3,by decide⟩ rfl entry.running page
  have pageWrites : Writes [frame s] s.mem (binderPage loader s).mem :=
    (binderPageMem loader s).symm ▸ late
  have pointerMem : (binderPointer loader s).mem = (binderPage loader s).mem := by
    change ((binderPage loader s).writeReg64 (.gpr 16) loader.binderAPI |>.setPC (sitePC (commonPC s.pc) 5)).mem = _
    exact registerPC_mem _ _ _ _
  have pointerWrites : Writes [frame s] s.mem (binderPointer loader s).mem :=
    pointerMem.symm ▸ pageWrites
  have five := executeCode (regs := regs) (c := c) (u := binderPage loader s) entry pageWrites member
    entry.common common_decoded ⟨4,by decide⟩ rfl entry.running loadPointer
  have six := executeCode (regs := regs) (c := c) (u := binderPointer loader s) entry pointerWrites member
    entry.common common_decoded ⟨5,by decide⟩ rfl entry.running
    (show (program s.pc).evalInst commonInstructions[5]! (binderPointer loader s) = atBinder loader s from rfl)
  exact one.append (two.append (three.append (four.append (five.append six))))

private theorem nextWordAway (p : Address) (i : Nat) (small : i < 8) :
    ¬ Within (p + 8#64) 8 (p + BitVec.ofNat 64 i) := by
  rintro ⟨j, low, equal⟩
  have word : BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + j) := by
    apply (BitVec.add_right_inj p).mp
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact equal
  have nat := congrArg BitVec.toNat word
  simp only [BitVec.toNat_ofNat] at nat
  have boundI : i < 2^64 := by omega
  have boundJ : 8 + j < 2^64 := by omega
  rw [Nat.mod_eq_of_lt boundI, Nat.mod_eq_of_lt boundJ] at nat
  omega

theorem helper_arguments {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry loader owned table s) (mode : loader.binding = .unresolved) :
    BindArguments s.pc (atBinder loader s) := by
  let u := cookieReady loader s
  have savedWords : (atBinder loader s).mem =
      (u.mem.write64 (frame s).base (u.readReg64 (.gpr 16))).write64
        ((frame s).base + 8#64) (u.readReg64 (.gpr 17)) := rfl
  have index : u.readReg64 (.gpr 16) = bindIndex.zeroExtend 64 := rfl
  have cookie : u.readReg64 (.gpr 17) = loaderCookie s.pc := rfl
  have writable := entry.slotWritable mode
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change (helperSaved loader s).mem.canRead (frame s).base 16 = true
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      stackReadable entry (helperFrameWrites loader s).2.2 (off := 0) (width := 16) (by decide)
  · change (atBinder loader s).mem.read64 (frame s).base = _
    rw [savedWords, read64_write64_disjoint _ _ _ _ (nextWordAway _), read64_write64, index]
  · change (atBinder loader s).mem.read64 ((frame s).base + 8#64) = _
    rw [savedWords, read64_write64, cookie]
  · exact (permissions_unchanged (helperFrameWrites loader s).2.1 _ _ _).trans writable

theorem binderReturns {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s)
    (mode : loader.binding = .unresolved) :
    Prefix s.pc (continuation s) loader regs c (atBinder loader s) [bindEvent s.pc (atBinder loader s)]
      (bindReturn s.pc loader.closeAPI regs (atBinder loader s)) := by
  have outside : loader.binderAPI ≠ continuation s := by
    have different := entry.separateReturns
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at different
    exact Ne.symm different.1.2
  exact .next (.bind entry.running outside rfl (helper_arguments entry mode)) (.empty _)

end Discv5.ShellClose.ARM64.MacOS
