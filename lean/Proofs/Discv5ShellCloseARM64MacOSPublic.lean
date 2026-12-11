import Proofs.Discv5ShellCloseARM64MacOSABI

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.ShellNow.ARM64.System (sitePC saved firstSave popPair popFinal)
open Discv5.Bucket.ARM64 (saveOrder)

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

def eventAt (base : Address) (code : List Instr) (i : Nat)
    (reads writes : List (Address × Nat) := []) : Observation :=
  ⟨sitePC base i, some code[i]!, reads, writes, none⟩

def mainEvent (base : Address) (i : Nat)
    (reads writes : List (Address × Nat) := []) : Observation :=
  eventAt base instructions i reads writes

def publicPrologue (base sp : Address) : List Observation :=
  [mainEvent base 0 [] [(sp - 64,16)], mainEvent base 1,
   mainEvent base 2 [] [(sp - 64 + 16,16)], mainEvent base 3 [] [(sp - 64 + 32,16)],
   mainEvent base 4 [] [(sp - 64 + 48,16)]]

def publicBranch (base ctx : Address) : List Observation :=
  [mainEvent base 5, mainEvent base 6 [(ctx,8)], mainEvent base 7, mainEvent base 8]

def publicStub (base : Address) : List Observation :=
  [eventAt (stubPC base) stubInstructions 0,
   eventAt (stubPC base) stubInstructions 1 [(lazySlot base,8)],
   eventAt (stubPC base) stubInstructions 2]

def publicBinder (base sp binder : Address) : List Observation :=
  [eventAt (helperPC base) helperInstructions 0 [(helperPC base + 8,4)],
   eventAt (helperPC base) helperInstructions 1,
   eventAt (commonPC base) commonInstructions 0,
   eventAt (commonPC base) commonInstructions 1,
   eventAt (commonPC base) commonInstructions 2 [] [(sp - 80,16)],
   eventAt (commonPC base) commonInstructions 3,
   eventAt (commonPC base) commonInstructions 4 [(binderSlot base,8)],
   eventAt (commonPC base) commonInstructions 5,
   ⟨binder, none, [(sp - 80,16)], [(lazySlot base,8)], some (.resolve bindIndex (loaderCookie base) (lazySlot base))⟩]

def publicPath (base sp ctx fd : Address) (loader : Loader) : List Observation :=
  if fd = closed then [] else
    [mainEvent base 9] ++ publicStub base ++
    (match loader.binding with
    | .resolved => []
    | .unresolved => publicBinder base sp loader.binderAPI) ++
    [⟨loader.closeAPI, none, [], [], some (.close fd)⟩, mainEvent base 10, mainEvent base 11 [] [(ctx,8)]]

def publicReturn (base sp : Address) : List Observation :=
  [mainEvent base 12,
   mainEvent base 13 [(sp - 64 + 48,16)], mainEvent base 14 [(sp - 64 + 32,16)],
   mainEvent base 15 [(sp - 64 + 16,16)], mainEvent base 16 [(sp - 64,16)], mainEvent base 17]

def publicTrace (base sp ctx fd : Address) (loader : Loader) : List Observation :=
  publicPrologue base sp ++ publicBranch base ctx ++ publicPath base sp ctx fd loader ++ publicReturn base sp

private theorem entryPC (pc : Address) : sitePC pc 0 = pc := by simp [sitePC]

theorem prologue_public (s : State) : prologueTrace s = publicPrologue s.pc s.sp := by
  have bottom : s.sp + (-64#64) = s.sp - 64 := BitVec.sub_eq_add_neg _ _ |>.symm
  unfold prologueTrace publicPrologue mainEvent eventAt
  simp only [observe]
  change ([⟨s.pc, some instructions[0]!, [], [(s.sp + (-64#64),16)], none⟩,
    ⟨sitePC s.pc 1, some instructions[1]!, [], [], none⟩,
    ⟨sitePC s.pc 2, some instructions[2]!, [], [(s.sp - 64 + 16,16)], none⟩,
    ⟨sitePC s.pc 3, some instructions[3]!, [], [(s.sp - 64 + 32,16)], none⟩,
    ⟨sitePC s.pc 4, some instructions[4]!, [], [(s.sp - 64 + 48,16)], none⟩] : List Observation) = _
  rw [bottom, entryPC]

theorem branch_public (s : State) : branchTrace s = publicBranch s.pc (context s) := by
  unfold branchTrace publicBranch mainEvent eventAt
  change ([_,
    ⟨sitePC s.pc 6, some instructions[6]!, [(context s + 0#64,8)], [], none⟩,
    _,_] : List Observation) = _
  rw [BitVec.add_zero]
  rfl

theorem stub_public (loader : Loader) (s : State) : stubTrace loader s = publicStub s.pc := by
  unfold stubTrace stubTraceFrom publicStub eventAt
  change ([⟨stubPC s.pc, some stubInstructions[0]!, [], [], none⟩,
    ⟨sitePC (stubPC s.pc) 1, some stubInstructions[1]!,
      [(imagePage (stubPC s.pc) + 0x9000 + 0x30,8)], [], none⟩,_] : List Observation) = _
  rw [entryPC, BitVec.add_assoc]
  rfl

private theorem helper_public (loader : Loader) (s : State) :
    helperTrace loader s = (publicBinder s.pc s.sp loader.binderAPI).take 2 := by
  unfold helperTrace publicBinder eventAt
  rw [entryPC]
  rfl

private theorem common_public (loader : Loader) (s : State) :
    commonTrace loader s = ((publicBinder s.pc s.sp loader.binderAPI).drop 2).take 6 := by
  have bottom : s.sp - 64#64 + (-16#64) = s.sp - 80#64 := by bv_omega
  unfold commonTrace publicBinder eventAt
  change ([⟨commonPC s.pc, some commonInstructions[0]!, [], [], none⟩, _,
    ⟨sitePC (commonPC s.pc) 2, some commonInstructions[2]!, [], [(s.sp - 64#64 + (-16#64),16)], none⟩,
    _,⟨sitePC (commonPC s.pc) 4, some commonInstructions[4]!,
      [(imagePage (sitePC (commonPC s.pc) 3) + 0x5000 + 0x28,8)], [], none⟩,_] : List Observation) = _
  rw [entryPC, bottom, BitVec.add_assoc]
  have address : imagePage (sitePC (commonPC s.pc) 3) + (0x5000 + 0x28) = binderSlot s.pc := rfl
  rw [address]
  change [_ , ⟨sitePC (commonPC s.pc) 1, some commonInstructions[1]!, [], [], none⟩, _,
    ⟨sitePC (commonPC s.pc) 3, some commonInstructions[3]!, [], [], none⟩, _,
    ⟨sitePC (commonPC s.pc) 5, some commonInstructions[5]!, [], [], none⟩] = (_ : List Observation)
  rw [entryPC]
  rfl

theorem import_public (loader : Loader) (s : State) :
    importTrace loader s = publicStub s.pc ++ (match loader.binding with
      | .resolved => []
      | .unresolved => publicBinder s.pc s.sp loader.binderAPI) := by
  unfold importTrace
  rw [stub_public]
  cases mode : loader.binding
  · rw [helper_public, common_public]
    rfl
  · rfl

private theorem store_public {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    storeTrace s (nativeState loader regs c s) =
      [mainEvent s.pc 10, mainEvent s.pc 11 [] [(context s,8)]] := by
  have pc : (nativeState loader regs c s).pc = sitePC s.pc 10 := return_state_pc entry
  have ctx : (nativeState loader regs c s).readReg64 (.gpr 19) = context s := return_context loader regs c s
  unfold storeTrace mainEvent eventAt
  change ([⟨(nativeState loader regs c s).pc, some instructions[10]!, [], [], none⟩,
    ⟨sitePC s.pc 11, some instructions[11]!, [], [((nativeState loader regs c s).readReg64 (.gpr 19) + 0#64,8)], none⟩] : List Observation) = _
  rw [pc, BitVec.add_zero, ctx]

theorem path_public {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    pathTrace loader regs c s = publicPath s.pc s.sp (context s) (found s) loader := by
  unfold pathTrace publicPath
  by_cases live : found s = closed
  · rw [if_pos live, if_pos live]
  · rw [if_neg live, if_neg live, import_public, store_public entry]
    have site : observe (selected s) instructions[9]! = mainEvent s.pc 9 := by
      have pc : (selected s).pc = sitePC s.pc 9 := by simp [selected, choiceSite, live, State.setPC]
      change (⟨(selected s).pc, some instructions[9]!, [], [], none⟩ : Observation) = _
      rw [pc]
      rfl
    rw [site]
    unfold closeEvent
    rw [closePC, closeDescriptor]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem restore_public (s u : State) (pc : u.pc = sitePC s.pc 13) (sp : u.sp = saveBase s) :
    restoreTrace s u = (publicReturn s.pc s.sp).drop 1 := by
  have p14 : u.pc + 4#64 = sitePC s.pc 14 := by rw [pc, Discv5.ShellNow.ARM64.System.site_succ]
  have p15 : u.pc + 4#64 + 4#64 = sitePC s.pc 15 := by rw [p14, Discv5.ShellNow.ARM64.System.site_succ]
  have p16 : u.pc + 4#64 + 4#64 + 4#64 = sitePC s.pc 16 := by rw [p15, Discv5.ShellNow.ARM64.System.site_succ]
  have p17 : u.pc + 4#64 + 4#64 + 4#64 + 4#64 = sitePC s.pc 17 := by rw [p16, Discv5.ShellNow.ARM64.System.site_succ]
  unfold restoreTrace publicReturn mainEvent eventAt
  change ([⟨u.pc, some instructions[13]!, [(u.sp + 48,16)], [], none⟩,
   ⟨u.pc + 4#64, some instructions[14]!, [(u.sp + 32,16)], [], none⟩,
   ⟨u.pc + 4#64 + 4#64, some instructions[15]!, [(u.sp + 16,16)], [], none⟩,
   ⟨u.pc + 4#64 + 4#64 + 4#64, some instructions[16]!, [(u.sp,16)], [], none⟩,
   ⟨u.pc + 4#64 + 4#64 + 4#64 + 4#64, some instructions[17]!, [], [], none⟩] : List Observation) = _
  rw [p17,p16,p15,p14,pc,sp]
  rfl

theorem trace_public {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    trace loader regs c s = publicTrace s.pc s.sp (context s) (found s) loader := by
  unfold trace publicTrace
  rw [prologue_public, branch_public, path_public entry]
  have ready := readyRestoring entry regs c
  have restored := restore_public s (clearStatus s (MacOS.ready loader regs c s)) rfl ready.sp
  rw [restored]
  have h : observe (MacOS.ready loader regs c s) instructions[12]! = mainEvent s.pc 12 := by
    change (⟨(MacOS.ready loader regs c s).pc, some instructions[12]!, [], [], none⟩ : Observation) = _
    rw [readyPC]
    rfl
  rw [h, List.append_assoc]
  rfl

end Discv5.ShellClose.ARM64.MacOS
