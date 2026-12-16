import ImportedProofs.Discv5PacketEncode.ARM64CipherReplay

namespace Discv5.PacketEncode.ARM64
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

open Crypto.Baseline (BorrowScope CallAccess DataRace borrow_accesses_race_free)
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)

structure ReturnedRights (held : BitVec 64 → Prop) (s t : State) : Prop where
  permissions : ∀ p, held p → t.mem.perm p = s.mem.perm p
  materialized : ∀ p, held p → t.mem.isLazyFree p = false

private theorem held_permissions {Image : Type} {images : Image → Program}
    {owner : BorrowScope} {peer : Peer owner} {tick : Nat} {s t : State} {events}
    (run : LinkedSchedule images peer tick s events t) :
    ∀ p, owner.protected p → t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step j q out op routine rest allowed _ _ _ _ _ _ ih =>
    intro p hp
    rw [ih p hp]
    have perm : (Crypto.ChaCha20.ARM64.execute op (peer.advance j q)).mem.perm p =
        (peer.advance j q).mem.perm p := by
      cases allowed with
      | localStep localOp => exact Crypto.Poly1305.ARM64.local_permissions _ localOp _ p
      | call => rfl
      | pure effects => rw [effects.keepsMemory]
    rw [perm]
    unfold Arm64.Memory.perm
    rw [← peer.cells j q trivial p hp]

private theorem returned_rights {Image : Type} {images : Image → Program}
    {owner child : BorrowScope} {peer : Peer owner} {tick : Nat} {s t : State} {events}
    {serial : Arm64.Memory}
    (run : LinkedSchedule images peer tick s events t)
    (stable : ∀ p, owner.protected p → s.mem.isLazyFree p = false)
    (refines : PermissionRefines child.protected serial t.mem)
    (frame : ∀ p, owner.protected p → ¬child.exclusive p → t.mem.cells p = s.mem.cells p) :
    ReturnedRights owner.protected s t := by
  refine ⟨held_permissions run,?_⟩
  intro p hp
  by_cases on : child.exclusive p
  · exact refines.materialized p (.inr on)
  · unfold Arm64.Memory.isLazyFree
    rw [frame p hp on]
    exact stable p hp

private theorem return_projection {s start out actual : State} {held : BitVec 64 → Prop}
    {stack dest : Crypto.Baseline.Region} (before : CPUProjection s = CPUProjection start)
    (after : CPUProjection out = CPUProjection actual) (ret : CipherReturn held stack dest s out)
    (frame : ∀ p, held p → ¬stack.Contains p → ¬dest.Contains p →
      actual.mem.cells p = start.mem.cells p) :
    CipherReturn held stack dest start actual := by
  have get (r : Reg) : actual.readReg64 r = out.readReg64 r :=
    (projection_read64 actual r).symm.trans ((congrArg (fun q : State => q.readReg64 r) after).symm.trans
      (projection_read64 out r))
  have prev (r : Reg) : s.readReg64 r = start.readReg64 r :=
    (projection_read64 s r).symm.trans ((congrArg (fun q : State => q.readReg64 r) before).trans
      (projection_read64 start r))
  have sp := congrArg State.sp before
  exact ⟨⟨(congrArg State.pc after).symm.trans (ret.abi.pc.trans (prev .lr)),
    (congrArg State.sp after).symm.trans (ret.abi.stack.trans sp),
    (congrArg State.status after).symm.trans ret.abi.running,
    fun k => (get _).trans ((ret.abi.saved k).trans (prev _))⟩,
    platform_transfer before after ret.reserved,(get _).trans ret.status,frame⟩

section
open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64

theorem mask_parent {s : Arm64.State} {link : BitVec 64} {image : BitVec 64 → Prop}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, maskImage base p → image p)
    (host : MaskPlatform base s)
    (stable : ∀ p, (packetScope l f image).protected p → s.mem.isLazyFree p = false)
    (peer : Peer (packetScope l f image)) (tick : Nat) :
    ∃ (out : State) (events : List wrapperSpecification.Event),
      LinkedSchedule (fun r : CtrRoutine => r.program base) peer tick s events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace base link l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f image) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f image).protected s out ∧
      CipherReturn (packetScope l f image).protected f.ctr f.masked s out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) := by
  obtain ⟨call,state,n,k,args,here,inside⟩ :=
    mask_entry site w arch sizes data rights loaded host
  obtain ⟨serial,events,ran,bound,trace,access,ret,encoded⟩ :=
    mask_certified call (idle call.scope) args sizes here n w.stack arch k
      (packetScope l f image).protected (fun _ _ _ _ => rfl)
  have cpu : CPUProjection call.cpu = CPUProjection s := by rw [state]; rfl
  have same : call.scope = wrapperScope base s 520 520 := by
    rw [WrapperInvocation.scope,state,n,k]
    rfl
  have mem : PermissionRefines call.scope.protected call.cpu.mem s.mem := by
    have fixed := viewMemory_refines call.scope s.mem (fun p h => stable p (inside.read p h))
    rw [state]
    rw [same] at fixed ⊢
    exact fixed
  have native := ctr_execution ran ret.abi.running
  obtain ⟨out,actual,regs,bytes,frame⟩ :=
    LinkedExecution.schedule_refined native inside peer call.permissions tick s cpu mem
  obtain ⟨_,_,_,dest,stack⟩ := here.regions w.stack arch
  have exclusive (p) : call.scope.exclusive p ↔ f.ctr.Contains p ∨ f.masked.Contains p := by
    change (wrapperStackRegion call.cpu).Contains p ∨
      (wrapperOutputRegion call.cpu call.outputExtent).Contains p ↔ _
    rw [k,dest,stack]
  refine ⟨out,events,actual,bound,trace,?_,returned_rights actual stable bytes frame,
    return_projection cpu regs ret ?_,?_⟩
  · intro e he act h
    have grant := inside.access (access e he act h)
    exact ⟨grant,fun j q => borrow_accesses_race_free _ _ _ grant (peer.accesses j q trivial)⟩
  · intro p hp offStack offDest
    exact frame p hp (fun h => ((exclusive p).mp h).elim offStack offDest)
  · exact encoded_of_refines (span := f.masked) encoded sizes.mask le_rfl
      (w.stack.area_address 3).2.1
      (fun p h => .inr ((exclusive p).mpr (.inr h))) bytes

end

section
open Arm64
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64

theorem seal_parent {s : Arm64.State} {link : BitVec 64} {image : BitVec 64 → Prop}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (data : SealData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, sealImage base p → image p)
    (host : SealPlatform base s)
    (stable : ∀ p, (packetScope l f image).protected p → s.mem.isLazyFree p = false)
    (used : i.flag ≠ 1)
    (peer : Peer (packetScope l f image)) (tick : Nat) :
    ∃ (out : State) (events : List specification.Event),
      LinkedSchedule (imageAt base) peer tick s events out ∧
      events.length ≤ sealBound i a ∧ SealTrace base link l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f image) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f image).protected s out ∧
      CipherReturn (packetScope l f image).protected f.gcm f.ciphertext s out ∧
      EncodedByteList out.mem f.ciphertext.base (cipherList i a) := by
  obtain ⟨call,state,n,m,k,args,here,inside⟩ :=
    seal_entry site w arch sizes data rights loaded host
  obtain ⟨serial,events,ran,bound,trace,access,ret,encoded⟩ :=
    seal_certified call (idle call.scope) args sizes used here w.stack arch k
      (packetScope l f image).protected (fun _ _ _ _ => rfl)
  have cpu : CPUProjection call.cpu = CPUProjection s := by rw [state]; rfl
  have same : call.scope = scope base s l.message.bytes 536 1304 := by
    rw [Invocation.scope,state,n,m,k]
    rfl
  have mem : PermissionRefines call.scope.protected call.cpu.mem s.mem := by
    have fixed := viewMemory_refines call.scope s.mem (fun p h => stable p (inside.read p h))
    rw [state]
    rw [same] at fixed ⊢
    exact fixed
  have native := LinkedSchedule.idle_execution ran ret.abi.running
  obtain ⟨out,actual,regs,bytes,frame⟩ :=
    LinkedExecution.schedule_refined native inside peer call.permissions tick s cpu mem
  obtain ⟨_,_,_,_,dest,stack⟩ := here.regions w.stack arch
  have exclusive (p) : call.scope.exclusive p ↔ f.gcm.Contains p ∨ f.ciphertext.Contains p := by
    change (callStack call.cpu).Contains p ∨
      (outputBuffer call.cpu call.outputExtent).Contains p ↔ _
    rw [k,dest,stack]
  refine ⟨out,events,actual,bound,trace,?_,returned_rights actual stable bytes frame,
    return_projection cpu regs ret ?_,?_⟩
  · intro e he act h
    have grant := inside.access (access e he act h)
    exact ⟨grant,fun j q => borrow_accesses_race_free _ _ _ grant (peer.accesses j q trivial)⟩
  · intro p hp offStack offDest
    exact frame p hp (fun h => ((exclusive p).mp h).elim offStack offDest)
  · exact encoded_of_refines (span := f.ciphertext) encoded sizes.cipher le_rfl
      (w.stack.area_address 4).2.1
      (fun p h => .inr ((exclusive p).mpr (.inr h))) bytes

end

end Discv5.PacketEncode.ARM64
