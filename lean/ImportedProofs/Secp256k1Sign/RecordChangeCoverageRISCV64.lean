import ImportedProofs.Secp256k1Sign.RecordChangeScopeRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeBothRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

variable {snapshot : List Copy.RISCV64.Access} {tick : Nat} {ep : Bool}
    {caller call : RegisterMachine} {event : EntrySet.Entry}

def Confined (r : Runtime layout p.ordinary) (s : CPU) (edge : Block) :=
  Covered layout (observedBlock (addresses r.initial) s edge)

def BeforeSign (r : Runtime layout p.ordinary) (t v : CPU) (ep : Bool) :=
  ∀ edge ∈ prefixBlocks ep, Confined r (prefixState r.initial t v ep edge) edge

theorem Updated.starting {tr}
    (first : Entered r m) (h : Updated r b n out t v x sk snapshot req tr)
    (branch : StatusRun r tick req.endpoint out v k) :
    BeforeSign r t v req.endpoint := by
  obtain ⟨_,_,enter,save⟩ := first
  obtain ⟨_,join,check⟩ := branch
  cases h with
  | entry steps _ _ _ _ =>
    obtain ⟨_,_,select,setup,call⟩ := steps
    intro edge hit
    simp [prefixBlocks,Request.endpoint,Request.setter] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · exact enter.within
    · exact save.within
    · exact select.within
    · exact setup.within
    · exact call.within
    · exact check.within
  | endpoint kind steps _ _ _ _ =>
    obtain ⟨_,_,select,setup,call⟩ := steps
    rw [kind] at join check ⊢
    simp only [if_true] at join
    intro edge hit
    simp [prefixBlocks] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact enter.within
    · exact save.within
    · exact select.within
    · exact setup.within
    · exact call.within
    · exact join.within
    · exact check.within

theorem SignedPrefix.sign {q : CPU} {j tick' last}
    (steps : SignedPrefix r m n w ep tick)
    (back : r.localRun tick' j q .status last) :
    ∀ edge ∈ signingBlocks, Confined r (signs (afterSetter ep w) q edge) edge := by
  obtain ⟨_,_,_,count,_,setup,call⟩ := steps
  intro edge hit
  simp [signingBlocks] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact count.within
  · exact setup.within
  · exact call.within
  · exact back.within

theorem InvokeRun.rollback (h : InvokeRun r tick m s .restore .restore n) :
    ∀ edge ∈ rollbackBlocks, Confined r (rollbackState s edge) edge := by
  obtain ⟨_,setup,call⟩ := h
  intro edge hit
  simp [rollbackBlocks] at hit
  rcases hit with rfl | rfl
  · exact setup.within
  · exact call.within

theorem InvokeRun.published {j tick' last}
    (h : InvokeRun r tick m (checked s) .emit .emit n)
    (skip : r.localRun tick' j v .done last) :
    ∀ edge ∈ publishBlocks, Confined r (emitState s v edge) edge := by
  obtain ⟨_,setup,call⟩ := h
  intro edge hit
  simp [publishBlocks] at hit
  rcases hit with rfl | rfl | rfl
  · exact setup.within
  · exact call.within
  · exact skip.within

end Discv5.RecordChange.RISCV64
