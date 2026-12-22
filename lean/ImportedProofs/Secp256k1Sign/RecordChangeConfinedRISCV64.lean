import ImportedProofs.Secp256k1Sign.RecordChangeChildrenRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCoverageRISCV64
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
set_option maxHeartbeats 740000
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

theorem confined_decrement
    (h : r.localRun tick m s .decrement n) : Confined r s .decrement := h.within

theorem confined_exit (h : r.localRun tick m s .exit n) : Confined r s .exit := h.within

theorem FailureRun.confined {i}
    (steps : SignedPrefix r m n w ep i) (start : BeforeSign r t w ep)
    (h : FailureRun r tick k out s)
    (finish : Confined r v .exit) :
    (journey r.initial t w s (unbuild s) r.initial v ep).Valid (Confined r) ep .failed := by
  obtain ⟨_,_,back,dec,restore⟩ := h
  exact ⟨start,fun _ => steps.sign back,fun _ => confined_decrement dec,fun _ => restore.rollback,
    fun no => (nomatch no),finish⟩

theorem Settled.confined {y last states tail q}
    (h : Settled r b t w y last tick x req sk key buffer actual capacity used out v states tail)
    (steps : SignedPrefix r m n w req.endpoint q)
    (start : BeforeSign r t w req.endpoint) :
    states.Valid (Confined r) req.endpoint (route x req sk) := by
  cases tail with
  | inl events =>
    obtain ⟨_,failed,_,failure,⟨_,_,_,_,finish⟩,eq⟩ := h
    rw [eq,failed]
    exact failure.confined steps start (confined_exit finish)
  | inr events =>
    obtain ⟨_,ok,_,⟨_,back,emit⟩,_,_,_,_,_,skip,finish,eq⟩ := h
    rw [eq,ok]
    exact ⟨start,fun _ => steps.sign back,fun no => (nomatch no),fun no => (nomatch no),
      fun _ => emit.published skip,confined_exit finish⟩

theorem Transaction.confined {states calls}
    {d : Ticket l r b m x req sk key live keep buffer actual capacity used}
    (h : Transaction d out v states calls) :
    states.Valid (Confined r) req.endpoint (route x req sk) := by
  obtain ⟨_,first,n,q,t,w,_,_,_,start,_,rest⟩ := h
  cases path : calls.signing with
  | some tr =>
    rw [path] at rest
    obtain ⟨_,_,_,_,_,_,_,_,steps,_,_,endRun⟩ := rest
    have status := steps
    obtain ⟨_,_,branch,_⟩ := status
    exact endRun.confined steps (start.starting first branch)
  | none =>
    rw [path] at rest
    obtain ⟨_,_,_,fullTable,⟨eq,_⟩,_,⟨_,branch,restore⟩,_,_,_,_,finish⟩ := rest
    rw [eq,route,if_pos fullTable]
    exact ⟨start.starting first branch,fun no => (no rfl).elim,fun no => (nomatch no),
      fun _ => restore.rollback,fun no => (nomatch no),confined_exit finish⟩

def localEvents (r : Runtime layout p.ordinary) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (states : Journey CPU) :=
  (observations (addresses r.initial) states.atBlock (path req.endpoint (route x req sk))).flatten

theorem Execution.safe {states calls}
    (h : Execution l r b x req sk key buffer actual capacity used out v states calls) :
    Covered layout (localEvents r x req sk states) ∧ ChildrenSafe r b x req actual calls := by
  obtain ⟨_,_,_,_,_,ran⟩ := h
  refine ⟨?_,ran.safe⟩
  intro access hit
  obtain ⟨tr,mem,inside⟩ := List.mem_flatten.mp hit
  obtain ⟨edge,hb,rfl⟩ := List.mem_map.mp mem
  exact all_positions ran.confined edge hb access inside

end Discv5.RecordChange.RISCV64
