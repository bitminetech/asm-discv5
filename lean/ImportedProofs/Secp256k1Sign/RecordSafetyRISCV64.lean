import ImportedProofs.Secp256k1Sign.RecordTailCoverageRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}


open Crypto.Baseline (BorrowScope Authority)
open Discv5.Hash.RISCV64 (wrappedAddress wrapperFrame keccak_hash_within)
open Discv5.IDSign.RISCV64 (Nested hashImage)
open Discv5.Reseed.RISCV64 (nativeObservation nativeCopyObservation)
variable {sk : Vector UInt8 32} {scope : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {c : Nested (linkedAddress l + relative l .sign)}
attribute [local irreducible] reference signature wire

def frontAccess (e : FrontEvents) (sites : SiteTrace) :=
  sites.1 ++ e.header.flatMap headerAccess ++ sites.2.1 ++ e.body.flatMap nativeCopyObservation ++
    sites.2.2.1 ++ e.digest ++ sites.2.2.2

def continuing : Option ContinuationEvents → Option (SiteTrace × Option (SiteTrace × Option StoreTrace)) → List Access
  | some (e,events,status,tail), some (sites,store) =>
      frontAccess e sites ++ (signAccess events ++ status) ++ closingAccess tail store
  | _, _ => []

def accesses (l : LinkLayout) (v : CPU) (ts : List RLPUInt.RISCV64.Access)
    (fields : List RoundEvents) (more : Option ContinuationEvents) (obs : WrapperTrace) :=
  openingAccess ts fields obs.1 ++ continuing more obs.2 ++ wrapperObservations v (exitBlock l)

theorem accesses_public {a b : Option ContinuationEvents} {v v' : CPU}
    (same : a.map observeMore = b.map observeMore)
    (exit : wrapperObservations v (exitBlock l) = wrapperObservations v' (exitBlock l))
    (ts fields obs) : accesses l v ts fields a obs = accesses l v' ts fields b obs := by
  unfold accesses
  rw [exit]
  cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at same <;>
    try contradiction
  · rfl
  case some.some left right =>
    obtain ⟨e,k,j,z⟩ := left
    obtain ⟨e',k',j',z'⟩ := right
    simp only [observeMore,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,final⟩ := same
    rcases obs with ⟨_,_|⟨sites,store⟩⟩
    · rfl
    · simp only [continuing,closing_public final store]

structure Loans (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (scope : BorrowScope) : Prop where
  visible : Visible layout p
  code : HashVisible layout l
  held : ∀ a, scope.protected a → layout.observed a
  outside : ¬layout.observed (initial.reg 1)

variable {v : CPU} {out : RegisterMachine} {ts fields more obs}
    (h : Observed layout p l initial entered x sk schedule plan tick v out ts fields more obs)
    (entry : Resources layout p l initial entered x sk schedule authority)
    (loans : Loans layout p l initial scope)

include h entry loans

theorem Observed.safe : Covered layout (accesses l v ts fields more obs) := by
  have visible := loans.visible
  cases h with
  | decline _ first start exit =>
    exact Covered.join (Covered.join (start.covered first entry.before visible)
      (by simp [continuing,Covered])) exit.actual.within
  | signed _ sign _ start last =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,first,built,go,_,digest,call,opening,rfl⟩ := start
    obtain ⟨_,tail,exit⟩ := last
    have front := (((((built.setup.covered.join (built.header.done.covered visible)).join
      built.copy.covered).join (built.body.transfer.covered visible)).join go.covered).join
      (digest.covered entry.images.copy loans.code)).join call.covered
    have signed := sign.covered entry.boundary loans.held
    exact Covered.join (Covered.join (opening.covered first entry.before visible)
      ((front.join signed).join (tail.covered visible))) exit.actual.within

theorem Observed.race_free :
    ∀ peer : Reseed.RISCV64.PeerWrite layout p.ordinary, ∀ a ∈ accesses l v ts fields more obs,
      a.Within (fun address => layout.backing address ≠ peer.physical) :=
  fun peer a ha => IDVerify.RISCV64.observation_disjoint (h.safe entry loans a ha) peer

theorem Observed.first_return :
    out.regs.get? .PC = some (initial.reg 1) ∧
    ∀ width, 0 < width → Access.fetch (initial.reg 1) width ∉ accesses l v ts fields more obs := by
  obtain ⟨view,abi,_⟩ := h.execution.platform
  refine ⟨view.regs.pc.trans (congrArg some abi.continuation),?_⟩
  intro width positive seen
  have hit := h.safe entry loans (.fetch (initial.reg 1) width) seen 0 positive
  exact loans.outside (by simpa using hit)

end Discv5.RecordBuild.RISCV64
