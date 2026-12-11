import ImportedProofs.Discv5ReseedRISCV64.SHAAdmission
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry outputBacking Kept)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

def copyBase (which : LinkedImage) (base : Addr) : Addr := base + childOffset which .copy
def shaBase (which : LinkedImage) (base : Addr) : Addr := base + childOffset which .sha
def copyEntered (which : LinkedImage) (base : Addr) (s : CPU) : CPU :=
  callState which .copy base (prefixState s)
noncomputable def copyAfter (layout : TranslatedMemory) (after : RegisterMachine) (s : CPU) : CPU :=
  projectedCPU after (projectedMemory layout after (setupMemory s))

structure WrapperGeometry (which : LinkedImage) (base : Addr) (s : CPU) : Prop where
  frame : PrefixGeometry s
  image : WrapperLoaded which base s.mem
  executable : s.mem.canExec base (_root_.Discv5.Reseed.RISCV64.image which).length = true
  fit : base.toNat + (_root_.Discv5.Reseed.RISCV64.image which).length ≤ 2^64
  aligned : base.toNat % 4 = 0
  pc : s.pc = base
  keySeparate : initialStackSeparate s

/-- These grants refer to the real loaded Copy image and ordinary RAM
regions for its caller-known destination, source and byte count. -/
structure CopyGrant (layout : TranslatedMemory) (p : CopyLayout)
    (which : LinkedImage) (base : Addr) (s : CPU) (initial : RegisterMachine) : Prop where
  copyAligned : (copyBase which base).toNat % 2 = 0
  mapping : ∀ a, p.physical a = layout.backing a
  source : ∀ i : Fin 32, layout.observed (s.reg 11 + BitVec.ofNat 64 i.val)
  destination : ∀ i : Fin 32, layout.observed (copyOutput s + BitVec.ofNat 64 i.val)
  sourceOutside : ∀ i : Fin 32, ∀ a ∈ prefixData s,
    ¬ writesAddress (s.reg 11 + BitVec.ofNat 64 i.val) a
  enter : ∀ m, SystemRegistersAgree initial m → RAMFrame layout.owned initial m →
    VirtualState layout m (copyEntered which base s) → Entry p (copyBase which base) m
  privateOutput : ∀ m, VirtualState layout m (copyEntered which base s) →
    ∀ a, outputBacking p m a.toNat → layout.owned a
  earlySlots : ∀ m, VirtualState layout m (copyEntered which base s) →
    ∀ j < 168, ¬ outputBacking p m (layout.backing (frame s + BitVec.ofNat 64 j)).toNat
  wrapperCells : ∀ m, VirtualState layout m (copyEntered which base s) →
    ∀ j < (image which).length, ¬ outputBacking p m (layout.backing (base + BitVec.ofNat 64 j)).toNat

theorem prefix_loaded {which : LinkedImage} {base : Addr} {s : CPU}
    (geometry : WrapperGeometry which base s) : WrapperLoaded which base (prefixState s).mem := by
  have access := LocalAccesses.of_trace fragment_offsets.1 geometry.image geometry.executable
    (prefix_permissions geometry.frame)
  have through {s : CPU} {code : List Discv5.LoadBE.RISCV64.Site}
      (path : LocalAccesses which base s code)
      (loaded : WrapperLoaded which base s.mem) :
      WrapperLoaded which base (run (code.filterMap projectedInstruction) s).mem := by
    induction path with
    | nil => exact loaded
    | @cons s site tail op projection image executable perms rest ih =>
      have selection : (site :: tail).filterMap projectedInstruction =
          (⟨op, site.encoding.width⟩ : Instruction) :: tail.filterMap projectedInstruction := by
        simp [projectedInstruction, projection]
      rw [selection, run_cons]
      exact ih (no_local_image_write _ _ image executable perms)
  exact through access geometry.image

theorem sameExec {initial current : CPU} (h : SamePermission initial current) (a : Addr) (n : Nat) :
    current.mem.canExec a n = initial.mem.canExec a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm]
    rw [← h a]
    congr 1
    exact ih _

theorem callState_mem (which : LinkedImage) (callee : Child) (base : Addr) (t : CPU) :
    (callState which callee base t).mem = t.mem := rfl

theorem callState_reg (which : LinkedImage) (callee : Child) (base : Addr) (t : CPU) (r : Reg) :
    (callState which callee base t).reg r = (t.put 1 (base + continuation callee)).reg r := by rfl

theorem prefix_current_mem (which : LinkedImage) (base : Addr) (s : CPU) :
    (copyEntered which base s).mem = setupMemory s := by
  unfold copyEntered
  rw [callState_mem]
  rfl

attribute [local irreducible] prefixState setupMemory

theorem copy_registers_concrete {layout : TranslatedMemory} {which : LinkedImage} {base : Addr}
    {s : CPU} {m : RegisterMachine} (view : VirtualState layout m (copyEntered which base s)) :
    Discv5.Copy.RISCV64.pointer m = copyOutput s ∧ Discv5.Copy.RISCV64.sourcePointer m = s.reg 11 ∧
    (Discv5.Copy.RISCV64.output m).size = 32 ∧ Discv5.Copy.RISCV64.link m = base + 80#64 := by
  obtain ⟨_,_,dst,src,len⟩ := prefix_registers s
  have d := view.regs.gprs 10
  have e := view.regs.gprs 11
  have count := view.regs.gprs 12
  have link := view.regs.gprs 1
  have held (r : Reg) (h0 : r ≠ 0) (h1 : r ≠ 1) :
      (copyEntered which base s).reg r = (prefixState s).reg r := by
    rw [copyEntered, callState_reg]
    simp only [reg_put, if_neg h0, if_neg h1]
  have ret : (copyEntered which base s).reg 1 = base + 80#64 := by
    rw [copyEntered, callState_reg]
    simp (config := {decide := true}) only [reg_put, if_true, if_false]
    rfl
  rw [held 10 (by decide) (by decide), dst] at d
  rw [held 11 (by decide) (by decide), src] at e
  rw [held 12 (by decide) (by decide), len] at count
  rw [ret] at link
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id] at d
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id] at e
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id] at count
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id] at link
  have pointer : Discv5.Copy.RISCV64.pointer m = copyOutput s := by
    have h := congrArg (fun n : Option Addr => n.getD 0) d
    exact h
  have source : Discv5.Copy.RISCV64.sourcePointer m = s.reg 11 := by
    have h := congrArg (fun n : Option Addr => n.getD 0) e
    exact h
  have length : (Discv5.Copy.RISCV64.output m).size = 32 := by
    have h := congrArg (fun n : Option Addr => (n.getD 0).toNat) count
    exact h
  have returnAddress : Discv5.Copy.RISCV64.link m = base + 80#64 := by
    have h := congrArg (fun n : Option Addr => n.getD 0) link
    exact h
  exact ⟨pointer,source,length,returnAddress⟩

theorem enteredCopy {layout : TranslatedMemory} {which : LinkedImage} {base : Addr}
    {s : CPU} {m : RegisterMachine} (p : CopyLayout)
    (geometry : WrapperGeometry which base s) (grant : CopyGrant layout p which base s m)
    (view : VirtualState layout m s) (platform : VirtualSHAPlatform layout m s) :
    ∃ afterPrefix entered, NativeLocalPath m (prefixSites.map (·.instr)) afterPrefix ∧
      stepScalar.run afterPrefix = .ok (some (callSite which .copy).instr) entered ∧
      VirtualState layout entered (copyEntered which base s) ∧
      SystemRegistersAgree m entered ∧ RAMFrame layout.owned m entered := by
  obtain ⟨before,path,projected,pc,sys,frame⟩ := nativePrefix geometry.frame view platform
    geometry.image geometry.executable geometry.fit geometry.aligned geometry.pc
  have pos : (prefixState s).pc = base + BitVec.ofNat 64 (callSite which .copy).offset := by
    cases which <;> exact pc
  have image := prefix_loaded geometry
  have execute := (sameExec (prefix_permissions_unchanged s) _ _).trans geometry.executable
  obtain ⟨even, fetchGeom⟩ := localFetchPermissions (call_site_linked which .copy).1 pos
    geometry.fit geometry.aligned image execute
  obtain ⟨fetch, _⟩ := platform.ram before _ sys (prefix_permissions_unchanged s) frame projected
  obtain ⟨entered,ran,after,system,_,storage,_⟩ := enterChild which .copy base pos image projected
    (platform.decode _ sys) fetch fetchGeom even grant.copyAligned
  exact ⟨before, entered, path, ran, after, sys.trans system, frame.trans storage⟩

theorem finishCopy {layout : TranslatedMemory} {which : LinkedImage} {base : Addr}
    {s : CPU} {m initial : RegisterMachine} {p : CopyLayout}
    (geometry : WrapperGeometry which base s) (grant : CopyGrant layout p which base s initial)
    (entry : Entry p (copyBase which base) m)
    (entered : VirtualState layout m (copyEntered which base s)) :
    ∃ after events, Call (copyBase which base) m after events ∧ events.length = 226 ∧
      VirtualState layout after (copyAfter layout after s) ∧
      MessageMemory s (copyAfter layout after s).mem ∧
      (copyAfter layout after s).pc = base + 80#64 ∧
      (copyAfter layout after s).reg 2 = frame s ∧ (copyAfter layout after s).reg 9 = s.reg 10 ∧
      WrapperLoaded which base (copyAfter layout after s).mem ∧ SamePermission s (copyAfter layout after s) ∧
      (∀ slot ∈ saveLocations, (copyAfter layout after s).mem.read64
        (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1) ∧
      (∀ a, ¬outputBacking p m (layout.backing a).toNat →
        (copyAfter layout after s).mem.read8 a = (setupMemory s).read8 a) ∧
      SystemRegistersAgree m after ∧ RAMFrame layout.owned m after := by
  obtain ⟨dst,source,count,continuation⟩ := copy_registers_concrete entered
  obtain ⟨after,events,call,length,kept,_,returns,_,ram⟩ := copyReturns entry (grant.privateOutput m entered)
  obtain ⟨sp,s1,_,_,_⟩ := prefix_registers s
  have projection := copy_virtual_state entry call entered
  rw [prefix_current_mem] at projection
  have untouched : ∀ i : Fin 32,
      (copyEntered which base s).mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) =
        s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) := by
    intro i
    rw [prefix_current_mem]
    unfold Arm64.Memory.read8 setupMemory prefixState
    rw [local_frame]
    intro a member
    rw [prefix_trace] at member
    exact grant.sourceOutside i a member
  have message := exact_postCopy entry call entered (prefix_current_mem which base s) geometry.keySeparate source dst count untouched
    grant.mapping grant.source grant.destination (grant.earlySlots m entered)
  rw [prefix_current_mem] at message
  have beforeCopy : WrapperLoaded which base (copyEntered which base s).mem := by
    rw [prefix_current_mem]
    unfold setupMemory
    exact prefix_loaded geometry
  have copyLoaded : WrapperLoaded which base (copyAfter layout after s).mem := by
    intro j within
    change (projectedMemory layout after (setupMemory s)).read8 _ = _
    rw [← prefix_current_mem which base s]
    exact (copy_preserved_cell entry call entered _ (grant.wrapperCells m entered j within)).trans
      (beforeCopy j within)
  have keyReg (r : Reg) (nonzero : r ≠ 0) (arg : r ≠ 1) :
      (projectedCPU m (setupMemory s)).reg r = (prefixState s).reg r := by
    rw [projected_reg, entered.regs.gprs r]
    simp only [Option.getD_some]
    rw [copyEntered, callState_reg]
    simp only [reg_put, if_neg nonzero, if_neg arg]
  have stackAfter : (copyAfter layout after s).reg 2 = frame s :=
    (projected_stack kept _ _).trans ((keyReg 2 (by decide) (by decide)).trans sp)
  have keyAfter : (copyAfter layout after s).reg 9 = s.reg 10 :=
    (projected_key_pointer kept _ _).trans ((keyReg 9 (by decide) (by decide)).trans s1)
  have pc : (copyAfter layout after s).pc = base + 80#64 := by
    change (after.regs.get? .PC).getD 0 = _
    rw [returns, continuation]
    rfl
  have perm : SamePermission s (copyAfter layout after s) := by
    intro a
    rw [show (copyAfter layout after s).mem.perm a = (setupMemory s).perm a from projected_permissions_rwx _ _ _ _]
    unfold setupMemory
    exact prefix_permissions_unchanged s a
  have slots (slot : Reg × Nat) (valid : slot ∈ saveLocations) :
      (copyAfter layout after s).mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
    refine (read64_of_bytes _ _ (setupMemory s) ?_).trans (setup_saved_slot geometry.keySeparate valid)
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have endSlot : slot.2 + 8 ≤ 104 := by
      have all : ∀ a ∈ saveLocations, a.2 + 8 ≤ 104 := by decide +kernel
      exact all slot valid
    have beforeSize : slot.2 + i.val < 168 := by have := i.isLt; omega
    have same := copy_preserved_cell entry call entered _ (grant.earlySlots m entered _ beforeSize)
    rw [prefix_current_mem] at same
    exact same
  have protectedRead (a : Addr) (h : ¬outputBacking p m (layout.backing a).toNat) : (copyAfter layout after s).mem.read8 a = (setupMemory s).read8 a := by
    have same := copy_preserved_cell entry call entered a h
    rw [prefix_current_mem] at same
    exact same
  rw [count] at length
  exact ⟨after,events,call,length,projection,message,pc,stackAfter,keyAfter,copyLoaded,perm,slots,
    protectedRead,copy_system_stable kept,ram⟩


def shaEntered (which : LinkedImage) (base : Addr) (afterCopy : CPU) : CPU :=
  callState which .sha base (resumeState afterCopy)

theorem enterSHA {layout : TranslatedMemory} {which : LinkedImage} {base : Addr}
    {initial afterCopy : CPU} {m entered : RegisterMachine}
    (geometry : WrapperGeometry which base initial)
    (view : VirtualState layout m afterCopy) (platform : VirtualSHAPlatform layout entered initial)
    (system : SystemRegistersAgree entered m) (frame : RAMFrame layout.owned entered m)
    (loaded : WrapperLoaded which base afterCopy.mem) (perms : SamePermission initial afterCopy)
    (pc : afterCopy.pc = base + 80#64) (alignedChild : (shaBase which base).toNat % 2 = 0) :
    ∃ resumed target, NativeLocalPath m (resumeSites.map (·.instr)) resumed ∧
      stepScalar.run resumed = .ok (some (callSite which .sha).instr) target ∧
      VirtualState layout target (shaEntered which base afterCopy) ∧
      SystemRegistersAgree m target ∧ RAMFrame layout.owned m target := by
  have executable := (sameExec perms _ _).trans geometry.executable
  obtain ⟨resumed,path,ready,pc',sys,ram⟩ := nativeResume view platform system perms frame loaded executable
    geometry.fit geometry.aligned pc
  have pos : (resumeState afterCopy).pc = base + BitVec.ofNat 64 (callSite which .sha).offset := by
    cases which <;> exact pc'
  have memory := resumed_memory afterCopy
  have preserved : WrapperLoaded which base (resumeState afterCopy).mem := memory.symm ▸ loaded
  have executing : (resumeState afterCopy).mem.canExec base (image which).length = true := memory.symm ▸ executable
  have permissions : SamePermission initial (resumeState afterCopy) := by
    intro p
    rw [memory]
    exact perms p
  obtain ⟨even, fetchGeom⟩ := localFetchPermissions (call_site_linked which .sha).1 pos
    geometry.fit geometry.aligned preserved executing
  obtain ⟨fetch, _⟩ := platform.ram resumed _ (system.trans sys) permissions (frame.trans ram) ready
  obtain ⟨target,ran,after,stable,_,storage,_⟩ := enterChild which .sha base pos preserved ready
    (platform.decode _ (system.trans sys)) fetch fetchGeom even alignedChild
  exact ⟨resumed,target,path,ran,after,sys.trans stable,ram.trans storage⟩

theorem sha_arguments {which : LinkedImage} {base : Addr} {s afterCopy : CPU}
    (stack : afterCopy.reg 2 = frame s) (keyReg : afterCopy.reg 9 = s.reg 10) :
    (shaEntered which base afterCopy).reg 2 = frame s ∧
    (shaEntered which base afterCopy).reg 10 = frame s + 112#64 ∧
    (shaEntered which base afterCopy).reg 11 = key s ∧
    (shaEntered which base afterCopy).reg 1 = base + 90#64 := by
  obtain ⟨sp,_,input,output⟩ := resumed_registers afterCopy
  have save (r : Reg) (h0 : r ≠ 0) (h1 : r ≠ 1) :
      (shaEntered which base afterCopy).reg r = (resumeState afterCopy).reg r := by
    change ((resumeState afterCopy).put 1 _).reg r = _
    simp only [reg_put, if_neg h0, if_neg h1]
  refine ⟨(save 2 (by decide) (by decide)).trans (sp.trans stack), ?_, ?_, ?_⟩
  · rw [save 10 (by decide) (by decide), input, stack]
    rfl
  · rw [save 11 (by decide) (by decide), output, keyReg]
    rfl
  · change ((resumeState afterCopy).put 1 _).reg 1 = _
    simp (config := {decide := true}) only [reg_put, if_true, if_false]
    rfl

theorem sha_message {which : LinkedImage} {base : Addr} {s afterCopy : CPU}
    (message : MessageMemory s afterCopy.mem) :
    MessageMemory s (shaEntered which base afterCopy).mem := by
  change MessageMemory s (resumeState afterCopy).mem
  rw [resumed_memory]
  exact message


end Discv5.Reseed.RISCV64
