import ImportedProofs.Secp256k1Sign.RecordLeafAccessARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : State} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

open Discv5.Baseline (Region)
open Discv5.Copy.ARM64 (Within destination source size)

/-- Borrowed instruction images and data regions of the non-cryptographic calls. -/
structure LeafLoans (l : LinkLayout) (base state work : Address) (scope : BorrowScope) : Prop where
  space : Space state work
  input : ∀ q, (⟨state,2096⟩ : Region).Contains q → scope.exclusive q
  workspace : ∀ q, (⟨work,2112⟩ : Region).Contains q → scope.exclusive q
  integer : ∀ q, (⟨target l base .sequence,84⟩ : Region).Contains q → scope.protected q
  field : ∀ part : Part, ∀ q, (⟨target l base part.edge,128⟩ : Region).Contains q → scope.protected q
  signature : ∀ q, (⟨target l base .signature,128⟩ : Region).Contains q → scope.protected q
  header : ∀ kind : Envelope, ∀ q, (⟨target l base kind.edge,76⟩ : Region).Contains q → scope.protected q
  body : ∀ kind : Envelope, ∀ q, Within (target l base kind.bodyEdge) 48 q → scope.protected q
  publish : ∀ q, Within (target l base .publish) 48 q → scope.protected q

theorem Started.access {trace} (h : Started l x sk s)
    (run : EncodedSequence x (sequenceCall l s) t trace)
    (loan : LeafLoans l s.pc (statePtr s) (workPtr s) scope) :
    EventsSafe scope uintAccess trace := by
  apply run.access
  · rw [RLPUInt.ARM64.code,h.reached.pc];exact loan.integer
  · have limit : (RLPUInt.ARM64.output (sequenceCall l s)).size ≤ 9 := RLPUInt.reference_bound _
    have dst := h.reached.dst
    intro q hit
    apply loan.workspace
    simp only [Region.Contains,workPtr,dst] at hit ⊢
    omega

theorem FieldRun.access {i e part events} (h : FieldRun l base state work x sk i e part s u t events)
    (loan : LeafLoans l base state work scope) : EventsSafe scope fieldAccess events := by
  obtain ⟨src,dst,_⟩ := loan.space.field_regions h.pos.iteration part
  apply h.done.access
  · rw [RLPBytes.ARM64.code,h.argsOK.targetPC];exact loan.field part
  · rw [h.pos.sizes.1]
    exact fun q found => .inr (loan.input q (src.contained q found))
  · rw [h.pos.sizes.2]
    exact fun q found => loan.workspace q (dst.contained q found)

theorem ListRun.access {kind events} (h : ListRun l base state work kind x s t events)
    (loan : LeafLoans l base state work scope) : EventsSafe scope headerAccess events := by
  apply h.done.access
  · rw [RLPHeader.ARM64.code,(list_args l base kind s).targetPC]
    exact loan.header kind
  · rw [h.pos.extent]
    exact fun q hit => loan.workspace q ((kind.region loan.space h.pos.early).1.contained q hit)

theorem Sealed.access {m sig events} (h : Sealed l base state work x sk m sig s t events)
    (pc : s.pc = base + 0xdc) (loan : LeafLoans l base state work scope) :
    EventsSafe scope fieldAccess events := by
  have pos := h.called.pos
  obtain ⟨read,write,_⟩ := sig_geometry loan.space pos.ready.fits
  have ip : (signatureCall l s).pc = target l base .signature := (signature_args l pc).1
  have src : RLPBytes.ARM64.input (signatureCall l s) = ⟨work + 1712,64⟩ := by
    rw [RLPBytes.ARM64.input,pos.ptr,pos.size];rfl
  have dst : RLPBytes.ARM64.output (signatureCall l s) = ⟨sigStart work x,66⟩ := by
    rw [RLPBytes.ARM64.output,pos.cursor,RLPBytes.ARM64.result,pos.bytes]
    exact congrArg (fun n => (⟨sigStart work x,n⟩ : Region)) pos.ready.size
  apply h.called.done.access
  · rw [RLPBytes.ARM64.code,ip];exact loan.signature
  · rw [src];exact fun q hit => .inr (loan.workspace q (read.contained q hit))
  · rw [dst];exact fun q hit => loan.workspace q (write.contained q hit)

theorem AppendRun.access {kind sig events} (h : AppendRun l base state work kind x sig s t events)
    (fit : (payload x).length ≤ 233) (loan : LeafLoans l base state work scope) :
    EventsSafe scope copyAccess events := by
  have a := body_args l base kind s
  have count : Copy.ARM64.size (bodyCall l base kind s) = (payload x).length := by
    rw [Copy.ARM64.size,a.size,h.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply h.transfer.access
  · rw [a.targetPC];exact loan.body kind
  · rw [source,a.source,h.top,count]
    rintro _ ⟨j,hj,rfl⟩
    exact .inr (loan.workspace _ (offset_in loan.space.workValid (by omega)))
  · rw [destination,a.pointer,h.cursor,count,Envelope.cursor]
    rintro _ ⟨j,hj,rfl⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have limit := (kind.body_bounds fit).2
    exact loan.workspace _ (offset_in loan.space.workValid (by omega))

theorem Produced.publish_access {m sig v xs ys events z trace}
    (h : Produced l base state work x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite (state + 184) 8 = true) (fit : (wire x sig).length ≤ 300)
    (copy : Transfer (publishEntry l v) z (wire x sig) trace)
    (loan : LeafLoans l base state work scope) : EventsSafe scope copyAccess trace := by
  obtain ⟨ip,_,_,dst,src,len⟩ := h.publish_args write fit
  have count : size (publishEntry l v) = (wire x sig).length := by
    rw [size,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply copy.access
  · rw [ip];exact loan.publish
  · rw [source,src,count]
    rintro _ ⟨j,hj,rfl⟩
    rw [show (1808 : Address) = BitVec.ofNat 64 1808 by rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact .inr (loan.workspace _ (offset_in loan.space.workValid (by omega)))
  · rw [destination,dst,count]
    rintro _ ⟨j,hj,rfl⟩
    rw [show (192 : Address) = BitVec.ofNat 64 192 by rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact loan.input _ (offset_in loan.space.stateValid (by omega))

end Discv5.RecordBuild.ARM64
