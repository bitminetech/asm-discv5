import ImportedProofs.Secp256k1Sign.RecordChangeEntryPairRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointPairRISCV64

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

open Discv5.Copy.RISCV64 in
def CopySafe (p : Placement) (base : Address) (s t : RegisterMachine) (trace : List Copy.RISCV64.Access) :=
  Entry p base s ∧ Copy.RISCV64.Call base s t trace ∧
  (∀ event ∈ trace, ∀ g ∈ event.granules, Discv5.RISCV64.LinuxRAM.Span (codeRegion base) g.1 g.2 ∧
    ∀ j, j < g.2 → p.executable (g.1 + BitVec.ofNat 64 j)) ∧
  (∀ addr ∈ trace.filterMap Copy.RISCV64.Access.read, (Copy.RISCV64.input s).Contains addr ∧ p.readable addr) ∧
  (∀ addr ∈ trace.filterMap Copy.RISCV64.Access.write, (output s).Contains addr ∧ p.writable addr) ∧
  (∀ physical, ¬outputBacking p s physical → t.mem[physical]? = s.mem[physical]?) ∧
  RAMFrame p.ordinary s t

theorem Copied.safe {base events} (h : Copied p base m n events) (entry : Copy.RISCV64.Entry p base m) :
    CopySafe p base m n events :=
  ⟨entry,h.1,_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry h.1⟩

def EditSafe (b : Bucket.RISCV64.Placement) (base : Address) (out : RegisterMachine) : UpdateTrace → Prop
  | .inl tr => ∃ k, let ip := base + relative .entry
      EntrySet.RISCV64.Entry b k ip ∧ EntrySet.RISCV64.Completed ip k out tr ∧
      (∀ e ∈ tr, EntrySet.RISCV64.Granted b k ip e) ∧ RAMFrame b.ordinary k out
  | .inr tr => ∃ k, let ip := base + relative .endpoint
      SetEndpoint.RISCV64.Entry b k ip ∧ SetEndpoint.RISCV64.Completed b ip k out tr ∧
      (∀ e ∈ tr, SetEndpoint.RISCV64.EventGranted b k ip e) ∧ RAMFrame b.ordinary k out

theorem Updated.safe {tr}
    (h : Updated r b n out t v x sk snapshot req tr) : EditSafe b r.initial.pc out tr := by
  cases h with
  | entry _ _ run _ _ =>
    have safe := _root_.RISCV64.discv5_entry_set.equal.memorySafety _ _ _ _ _ run.entered.entry run.run
    exact ⟨_,run.entered.entry,run.run,safe.1,safe.2.1⟩
  | endpoint _ _ _ run _ _ =>
    have safe := _root_.RISCV64.discv5_set_endpoint.equal.memorySafety _ _ _ _ _ run.entered.entry run.run
    exact ⟨_,run.entered.entry,run.run,safe.1,safe.2.1⟩

def TailSafe (p : Placement) (b : Bucket.RISCV64.Placement) (base : Address) (actual : Nat) : TailTrace → Prop
  | .inl tr => ∃ k out, CopySafe p (Recovery.target base) k out tr
  | .inr tr => ∃ k out, let ip := base + relative .emit
      EmitRecord.RISCV64.Entry b actual k ip ∧ EmitRecord.RISCV64.Completed ip k out tr ∧
      EmitRecord.RISCV64.TraceGrants b k ip tr ∧ RAMFrame b.ordinary k out ∧ EmitRecord.RISCV64.Unwritten b k out

theorem CopyExit.safe {events}
    (h : CopyExit r tick k s out v events) :
    ∃ start last, CopySafe p (Recovery.target r.initial.pc) start last events := by
  obtain ⟨grant,_,run,_,_⟩ := h
  exact ⟨_,_,run.1.safe ((Recovery.ready grant).entry grant)⟩

theorem Settled.safe {states tail}
    (h : Settled r b t w s k tick x req sk key buffer actual capacity used out v states tail) :
    TailSafe p b r.initial.pc actual tail := by
  cases tail with
  | inl events =>
    obtain ⟨_,_,_,_,run,_⟩ := h
    exact run.safe
  | inr events =>
    obtain ⟨_,_,_,_,pub,_,_,run,_⟩ := h
    have safe := _root_.RISCV64.discv5_emit_record.equal.memorySafety _ _ _ _ _ _ pub.entry run.1
    exact ⟨_,_,pub.entry,run.1,safe⟩

def SignSafe (layout : TranslatedMemory) (x : Input) (req : Request) : Option (List Access) → Prop
  | none => full x req.writes = true
  | some tr => Covered layout tr

def ChildrenSafe (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (x : Input) (req : Request) (actual : Nat) (calls : ChildTrace) :=
  ∃ m n out, CopySafe p (copyPC r.initial) m n calls.snapshot ∧ EditSafe b r.initial.pc out calls.setter ∧
    SignSafe layout x req calls.signing ∧ TailSafe p b r.initial.pc actual calls.last

theorem Transaction.safe {states calls}
    {d : Ticket l r b m x req sk key live keep buffer actual capacity used}
    (h : Transaction d out v states calls) : ChildrenSafe r b x req actual calls := by
  obtain ⟨_,_,n,q,_,_,saved,_,_,start,_,rest⟩ := h
  refine ⟨m,n,q,saved.1.safe ((at_save d.op.save).entry d.op.save),start.safe,?_⟩
  cases path : calls.signing with
  | some tr =>
    rw [path] at rest
    obtain ⟨_,_,_,_,_,_,_,_,_,_,run,finish⟩ := rest
    exact ⟨run.effect,finish.safe⟩
  | none =>
    rw [path] at rest
    obtain ⟨events,eq,_,bad,_,_,_,run⟩ := rest
    rw [eq]
    exact ⟨bad,run.safe⟩

end Discv5.RecordChange.RISCV64
