import ImportedProofs.Discv5HashRISCV64.LocalObservations
import ImportedProofs.Discv5HashRISCV64.DigestAdmission
import ImportedProofs.Discv5HashRISCV64.KeccakRebase

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000000

theorem LogicalLocalPath.keeps_memory_authority {linked : LinkedImage} {base : Addr}
    {s out : CPU} {block : List Site} (path : LogicalLocalPath linked base s block out)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base 104 = true) :
    WrapperLoaded linked base out.mem ∧ out.mem.canExec base 104 = true ∧ SamePermission s out := by
  induction path with
  | nil => exact ⟨loaded,executable,fun _ => rfl⟩
  | @cons current out site tail op first rest ih =>
    let i : Instruction := ⟨op,site.encoding.width⟩
    have nextCode := no_local_image_write i current loaded executable first.data
    have nextExe := (permitted_step_exec i current base 104).trans executable
    obtain ⟨code,exec,perms⟩ := ih nextCode nextExe
    exact ⟨code,exec,fun a => (step_keeps_permissions i current a).trans (perms a)⟩

theorem site_fetch {linked : LinkedImage} {s : CPU} (kind : Target)
    (pos : s.pc = callPC linked kind)
    (code : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (exe : s.mem.canExec (wrappedAddress linked) 104 = true) :
    s.pc.toNat % 2 = 0 ∧ WrapperFetchPermission s := by
  have fit : (wrappedAddress linked).toNat + 104 ≤ 2^64 := by cases linked <;> decide +kernel
  have align : (wrappedAddress linked).toNat % 4 = 0 := by cases linked <;> decide +kernel
  exact localFetchPermissions (member linked kind) pos fit align code exe

theorem entered_memory (linked : LinkedImage) (kind : Target) (s : CPU) :
    (enteredState linked kind s).mem = s.mem := rfl

theorem prefix_peer_run {linked : LinkedImage} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {s : CPU} {m : RegisterMachine}
    (geometry : PrefixGeometry s)
    (code : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (exe : s.mem.canExec (wrappedAddress linked) 104 = true)
    (pc : s.pc = wrappedAddress linked)
    (platform : PeerPlatform layout ordinary m s) (view : VirtualState layout m s)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = (prefixBlock linked).length)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ mid out,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m peers (prefixBlock linked)
        (entryObservation linked s) mid ∧
      PeerLocalPath layout ordinary mid [peer] [(edge linked .copy).instr] out ∧
      NativeEffects (applyPeer mid peer) out ∧
      VirtualState layout out (copyEntered linked s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧
      WrapperLoaded linked (wrappedAddress linked) (copyEntered linked s).mem := by
  obtain ⟨logical,near⟩ := prefix_logical geometry code exe pc
  obtain ⟨nextCode,nextExe,authority⟩ := logical.keeps_memory_authority code exe
  obtain ⟨mid,schedule,state,system,frame⟩ := logical.scheduled platform view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) peers ticks
  rw [prefix_observation logical] at schedule
  obtain ⟨even,fetch⟩ := site_fetch .copy near nextCode nextExe
  obtain ⟨out,jal,entered,sys,ram,effects⟩ := enter_scheduled_child platform linked .copy
    near nextCode state system authority frame fetch even peer
  refine ⟨mid,out,schedule,jal,effects,?_,system.trans sys,frame.trans ram,?_⟩
  · rw [copyEntered]
    exact entered
  · rw [copyEntered, entered_memory]
    exact nextCode

end Discv5.Hash.RISCV64

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (allPerm_true_iff)
set_option maxHeartbeats 1200000
set_option maxRecDepth 1000000

theorem retained_exec {s out : CPU} (p : SamePermission s out) (a : Addr) (n : Nat)
    (go : s.mem.canExec a n = true) : out.mem.canExec a n = true := by
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro i hi
  rw [← p (a + BitVec.ofNat 64 i)]
  exact (allPerm_true_iff _ (·.x) _ _).mp go i hi

theorem retained_read {s out : CPU} (p : SamePermission s out) (a : Addr) (n : Nat)
    (go : s.mem.canRead a n = true) (stableRead : out.mem.allNoLazyFree a n = true) :
    out.mem.canRead a n = true := by
  simp only [Arm64.Memory.canRead,Bool.and_eq_true] at go ⊢
  refine ⟨(allPerm_true_iff _ (·.r) _ _).mpr ?_,stableRead⟩
  intro i hi
  rw [← p (a + BitVec.ofNat 64 i)]
  exact (allPerm_true_iff _ (·.r) _ _).mp go.1 i hi

def digestEntered (linked : LinkedImage) (kind : Target) (s : CPU) : CPU :=
  enteredState linked kind (afterSelector (digestArgs s))

theorem digest_entered_memory (linked : LinkedImage) (kind : Target) (s : CPU) :
    (digestEntered linked kind s).mem = s.mem := by
  rw [digestEntered,entered_memory]
  unfold afterSelector selectorOp
  simp only [Instruction.step]
  split <;> exact (digest_arg_effects s).2.2.2.2

theorem digest_entered_regs (linked : LinkedImage) (kind : Target) (s : CPU) :
    (digestEntered linked kind s).reg 2 = s.reg 2 ∧
    (digestEntered linked kind s).reg 10 = s.reg 2 + 112#64 ∧
    (digestEntered linked kind s).reg 11 = s.reg 9 ∧
    (digestEntered linked kind s).reg 1 = resumePC linked kind ∧
    (digestEntered linked kind s).pc = destination linked kind := by
  obtain ⟨sp,_,a,b,_⟩ := digest_arg_effects s
  have selectReg (t : CPU) (r : Reg) : (afterSelector t).reg r = t.reg r := by
    unfold afterSelector selectorOp
    simp only [Instruction.step]
    split <;> rfl
  change ((afterSelector (digestArgs s)).put 1 (resumePC linked kind)).reg 2 = s.reg 2 ∧
    ((afterSelector (digestArgs s)).put 1 (resumePC linked kind)).reg 10 = s.reg 2 + 112#64 ∧
    ((afterSelector (digestArgs s)).put 1 (resumePC linked kind)).reg 11 = s.reg 9 ∧
    ((afterSelector (digestArgs s)).put 1 (resumePC linked kind)).reg 1 = resumePC linked kind ∧
    destination linked kind = destination linked kind
  simp (config := {decide := true}) only [reg_put,selectReg,if_true,if_false]
  exact ⟨sp,a,b,True.intro⟩

theorem digest_peer_run {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {s copied : CPU} {m before : RegisterMachine}
    (platform : PeerPlatform layout ordinary before s)
    (mapped : VirtualState layout m copied)
    (sys : SystemRegistersAgree before m) (frame : RAMFrame ordinary before m)
    (perms : SamePermission s copied)
    (code : WrapperLoaded linked (wrappedAddress linked) copied.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (resume : copied.pc = resumePC linked .copy)
    (selected : copied.reg 18 = s.reg 13)
    (argPeers : List (Option (PeerWrite layout ordinary)))
    (ticks : argPeers.length = (digestArgsBlock linked).length)
    (selectPeer branchPeer : Option (PeerWrite layout ordinary)) :
    let kind := digestKind (s.reg 13)
    ∃ args selected out,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m argPeers (digestArgsBlock linked)
        (argsObservation linked) args ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) args [selectPeer] [selectorSite linked]
        (selectorObservation linked) selected ∧
      PeerLocalPath layout ordinary selected [branchPeer] [(edge linked kind).instr] out ∧
      NativeEffects (applyPeer selected branchPeer) out ∧
      VirtualState layout out (digestEntered linked kind copied) ∧
      SystemRegistersAgree before out ∧ RAMFrame ordinary before out ∧
      SamePermission s (digestEntered linked kind copied) := by
  let kind := digestKind (s.reg 13)
  have copiedExec := retained_exec perms _ _ executable
  obtain ⟨argPath,argPC⟩ := digest_args_logical code copiedExec resume
  obtain ⟨argCode,argExec,argPerms⟩ := argPath.keeps_memory_authority code copiedExec
  have currentPerms : SamePermission s (digestArgs copied) := fun a => (perms a).trans (argPerms a)
  obtain ⟨args,argTrace,argView,argSys,argFrame⟩ := argPath.scheduled platform mapped sys perms frame argPeers ticks
  rw [args_observation argPath] at argTrace
  obtain ⟨selectPath,selectPC,_,_⟩ := selector_correct argCode argExec argPC
  have argSelect : (digestArgs copied).reg 18 = s.reg 13 := (digest_arg_effects copied).2.1.trans selected
  rw [argSelect] at selectPC
  obtain ⟨selectCode,selectExec,selectPerms⟩ := selectPath.keeps_memory_authority argCode argExec
  have allPerms : SamePermission s (afterSelector (digestArgs copied)) :=
    fun a => (currentPerms a).trans (selectPerms a)
  obtain ⟨selected,selectTrace,selectView,selectSys,selectFrame⟩ :=
    selectPath.scheduled platform argView (sys.trans argSys) currentPerms (frame.trans argFrame) [selectPeer] rfl
  rw [selector_observation argPC] at selectTrace
  obtain ⟨even,canFetch⟩ := site_fetch kind selectPC selectCode selectExec
  have readySys := (sys.trans argSys).trans selectSys
  have readyFrame := (frame.trans argFrame).trans selectFrame
  obtain ⟨out,jal,done,closeSys,closeFrame,effects⟩ :=
    enter_scheduled_child platform linked kind selectPC selectCode selectView readySys allPerms readyFrame
      canFetch even branchPeer
  refine ⟨args,selected,out,argTrace,selectTrace,jal,effects,?_,readySys.trans closeSys,readyFrame.trans closeFrame,?_⟩
  · rw [digestEntered]
    exact done
  · intro a
    rw [digest_entered_memory]
    exact perms a

end Discv5.Hash.RISCV64
