import ImportedProofs.Secp256k1Sign.RecordLeafAccessRISCV64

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


variable {sk : Vector UInt8 32}

theorem Dispatch.covered {code edge}
    (h : Dispatch layout p l edge plan tick s code m u) :
    Covered layout (wrapperObservations s code ++ fetches edge l (linkedAddress l)) := by
  obtain ⟨_,path,_⟩ := h.path
  exact Covered.join path.within h.safeFetch

theorem BeforeAssets.fetch (entry : BeforeAssets layout p l s entered) :
    Covered layout (fetches .sequence l (linkedAddress l)) := by
  have path := entry_loaded entry.start.caller entry.pc entry.stack entry.seqRead
  obtain ⟨code,perms⟩ := path.keeps entry.start.caller
  have platform := entry.helpers.os.wrapper
  obtain ⟨mid,_,projected,sys,frame⟩ := path.scheduled platform entry.start.view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _)
    (List.replicate (entryPrefix l).length none) (by simp)
  have atCall : (openedState s).pc = linkedAddress l + BitVec.ofNat 64 (callSite l .sequence).offset := by
    rw [(entry_effect s).pc,entry.pc]
    rfl
  obtain ⟨_,_,_,_,_,_,safe⟩ := code.call .sequence platform atCall projected sys perms frame none
  exact safe

theorem FieldRun.covered {idx e part peers peer atCall mid last events}
    (h : FieldRun layout p l initial entered state work x sk idx e part s m peers peer plan tick
      atCall mid last events t) (visible : Visible layout p) :
    Covered layout (setupEvents l part s ++ events.flatMap fieldAccess) := by
  obtain ⟨_,ran,_⟩ := h.serial
  exact Covered.join (Covered.join h.steps.steps.within h.steps.safeFetch) (ran.covered visible)

def roundAccess (r : RoundEvents) :=
  r.test ++ r.offset ++ (r.setupKey ++ r.key.flatMap fieldAccess) ++
    (r.setupValue ++ r.value.flatMap fieldAccess) ++ r.step

theorem Round.covered {idx e events}
    (h : Round layout p l initial entered state work x sk idx e plan tick s m events t u)
    (visible : Visible layout p) : Covered layout (roundAccess events) := by
  cases h with
  | pair _ _ check loc first second step =>
    exact Covered.join (Covered.join (Covered.join (Covered.join check.within loc.within)
      (first.covered visible)) (second.covered visible)) step.within

theorem Rounds.covered {n fields}
    (h : Rounds layout p l initial entered state work x sk plan tick s m n fields t u)
    (visible : Visible layout p) : Covered layout (fields.flatMap roundAccess) := by
  induction h with
  | zero => simp [Covered]
  | succ _ _ one ih =>
    rw [List.flatMap_append,List.flatMap_singleton]
    exact ih.join (one.covered visible)

def openingAccess (trace : List RLPUInt.RISCV64.Access) (fields : List RoundEvents) (e : OpeningEvents) :=
  e.entry ++ trace.flatMap sequenceAccess ++ e.index ++ fields.flatMap roundAccess ++ e.tableCheck ++ e.guard

theorem Opening.covered {trace fields v z seen}
    (h : Opening layout p l x sk initial entered m plan (sequenceTick l tick) trace fields v z seen)
    (first : Prefix layout p l x sk initial entered plan tick m v z trace fields)
    (entry : BeforeAssets layout p l initial entered) (visible : Visible layout p) :
    Covered layout (openingAccess trace fields seen) := by
  obtain ⟨_,ran,_⟩ := first.entry
  cases h with
  | seen _ run _ index path check step =>
    exact Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join
      ran.within entry.fetch) (run.covered visible)) index.within) (path.covered visible))
      check.1.within) step.within

end Discv5.RecordBuild.RISCV64
