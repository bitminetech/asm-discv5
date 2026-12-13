import ImportedProofs.Discv5HashRISCV64.Functional
import ImportedProofs.Discv5HashRISCV64.Frame

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Copy.RISCV64 (Placement Entry outputBacking)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 900000
set_option maxRecDepth 1000000

structure SetupSchedule (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) (s : CPU) where
  prologue : List (Option (PeerWrite layout ordinary))
  prefixLength : prologue.length = (prefixBlock linked).length
  enterCopy : Option (PeerWrite layout ordinary)
  copy : List (Option (PeerWrite layout ordinary))
  copyLength : copy.length = 7 * (s.reg 11).toNat + 2
  args : List (Option (PeerWrite layout ordinary))
  argsLength : args.length = (digestArgsBlock linked).length
  selector : Option (PeerWrite layout ordinary)
  enterDigest : Option (PeerWrite layout ordinary)

/-- The Copy call inherits the Hash entry system registers and metadata
through the wrapper prefix and any permitted peer writes. -/
structure PlatformCopy (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (initial : CPU) (hashNativeEntry : RegisterMachine) : Prop where
  atCall : ∀ m, VirtualState layout m (copyEntered linked initial) →
    SystemRegistersAgree hashNativeEntry m → RAMFrame ordinary hashNativeEntry m →
    Entry p (destination linked .copy) m ∧
    CopyProjection layout p linked initial m ∧
    (∀ a, outputBacking p m a.toNat → ordinary a) ∧
    (∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p (destination linked .copy) m peer)

  outputWithin : ∀ m, VirtualState layout m (copyEntered linked initial) →
    SystemRegistersAgree hashNativeEntry m → RAMFrame ordinary hashNativeEntry m →
    ∀ a, outputBacking p m (layout.backing a).toNat → (wrapperStack initial).Contains a

inductive SetupTrace (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (initial : CPU) (schedule : SetupSchedule layout ordinary linked initial) :
    RegisterMachine → RegisterMachine → Prop where
  | complete {m prologue copyEntry copyReturn argEnd select child : RegisterMachine} {events}
    (setup : ScheduledLocal layout ordinary linked (wrappedAddress linked) m schedule.prologue (prefixBlock linked)
      (entryObservation linked initial) prologue)
    (copyLink : PeerLocalPath layout ordinary prologue [schedule.enterCopy] [(edge linked .copy).instr] copyEntry)
    (copyLinkEffects : NativeEffects (applyPeer prologue schedule.enterCopy) copyEntry)
    (copy : ScheduledCopyPath layout ordinary (destination linked .copy) copyEntry schedule.copy events copyReturn)
    (copyEvents : events = Discv5.Copy.RISCV64.publicTrace (destination linked .copy) (initial.reg 11).toNat
      (wrapperFrame initial + 136#64) (initial.reg 10))
    (args : ScheduledLocal layout ordinary linked (wrappedAddress linked) copyReturn schedule.args (digestArgsBlock linked)
      (argsObservation linked) argEnd)
    (selectTrace : ScheduledLocal layout ordinary linked (wrappedAddress linked) argEnd [schedule.selector] [selectorSite linked]
      (selectorObservation linked) select)
    (digestLink : PeerLocalPath layout ordinary select [schedule.enterDigest]
      [(edge linked (digestKind (initial.reg 13))).instr] child)
    (digestLinkEffects : NativeEffects (applyPeer select schedule.enterDigest) child) :
    SetupTrace layout ordinary linked initial schedule m child

structure DigestReady (linked : LinkedImage) (initial call : CPU) : Prop where
  code : WrapperLoaded linked (wrappedAddress linked) call.mem
  permissions : SamePermission initial call
  message : EncodedByteList call.mem (call.reg 10) (hashMessage initial)
  slots : ∀ u ∈ saveLocations, call.mem.read64 (wrapperFrame initial + BitVec.ofNat 64 u.2) = initial.reg u.1
  stack : call.reg 2 = wrapperFrame initial
  input : call.reg 10 = wrapperFrame initial + 112#64
  output : call.reg 11 = initial.reg 12
  link : call.reg 1 = resumePC linked (digestKind (initial.reg 13))
  pc : call.pc = destination linked (digestKind (initial.reg 13))
  eager : KeepsEager initial.mem call.mem
  frame : ∀ a, ¬(wrapperStack initial).Contains a → call.mem.read8 a = initial.mem.read8 a

theorem hash_setup {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial : CPU} {m : RegisterMachine} {p : Placement}
    (geometry : PrefixGeometry initial) (code : WrapperLoaded linked (wrappedAddress linked) initial.mem)
    (executable : initial.mem.canExec (wrappedAddress linked) 104 = true)
    (pc : initial.pc = wrappedAddress linked)
    (platform : PeerPlatform layout ordinary m initial) (view : VirtualState layout m initial)
    (copyPlatform : PlatformCopy layout ordinary p linked initial m)
    (schedule : SetupSchedule layout ordinary linked initial) :
    ∃ native child, SetupTrace layout ordinary linked initial schedule m native ∧
      VirtualState layout native child ∧ SystemRegistersAgree m native ∧ RAMFrame ordinary m native ∧
      DigestReady linked initial child := by
  obtain ⟨prologue,copyInput,setup,copyLink,copyLinkEffects,nativeEntry,sys,frame,prefixCode⟩ :=
    prefix_peer_run geometry code executable pc platform view schedule.prologue schedule.prefixLength schedule.enterCopy
  obtain ⟨entry,projection,owned,permits⟩ := copyPlatform.atCall copyInput nativeEntry sys frame
  obtain ⟨copyReturn,copied,events,copyTrace,accepted,copiedView,encoding,resume,sp,out,selector,codeAfter,
    perms,slots,protectedRead,eager,afterSys,afterFrame,_⟩ :=
    copy_stage entry nativeEntry projection prefixCode owned permits schedule.copy schedule.copyLength
  obtain ⟨args,selected,final,argsTrace,selectTrace,digestLink,digestLinkEffects,digestView,stable,framed,access⟩ :=
    digest_peer_run platform copiedView (sys.trans afterSys) (frame.trans afterFrame) perms codeAfter executable
      resume selector schedule.args schedule.argsLength schedule.selector schedule.enterDigest
  let kind := digestKind (initial.reg 13)
  let child := digestEntered linked kind copied
  have mem : child.mem = copied.mem := digest_entered_memory linked kind copied
  obtain ⟨stack,input,output,link,pos⟩ := digest_entered_regs linked kind copied
  have childMessage : EncodedByteList child.mem (child.reg 10) (hashMessage initial) := by
    rw [mem,input,sp]
    exact encoding
  refine ⟨final,child,.complete setup copyLink copyLinkEffects copyTrace accepted argsTrace selectTrace digestLink digestLinkEffects,
    digestView,stable,framed,?_⟩
  refine ⟨mem.symm ▸ codeAfter,access,childMessage,mem.symm ▸ slots,
    stack.trans sp,input.trans (congrArg (· + 112#64) sp),output.trans out,link,pos,mem.symm ▸ eager,?_⟩
  intro a outside
  have within := copyPlatform.outputWithin copyInput nativeEntry sys frame
  rw [mem,protectedRead a (fun hit => outside (within a hit))]
  exact setup_headers_outside (linked := linked) geometry outside

end Discv5.Hash.RISCV64
