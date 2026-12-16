import ImportedProofs.Discv5NodesRecord.X86_64Public

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

theorem pair_runs {ha hb : History l} (same : SameInput e f)
    (left : Run e ha u) (right : Run f hb w) : PairedTrace e f ha hb := by
  cases left with
  | bytes ka =>
    cases right with
    | bytes kb =>
      exact .bytes
    | large kb largeB =>
      have conflict := ka.symm.trans (same.item.trans kb)
      contradiction
    | rejected kb smallB second badB =>
      have conflict := ka.symm.trans (same.item.trans kb)
      contradiction
    | checked kb smallB second _ _ siteB visitB =>
      have conflict := ka.symm.trans (same.item.trans kb)
      contradiction
  | large ka largeA =>
    cases right with
    | bytes kb =>
      have conflict := ka.symm.trans (same.item.trans kb)
      contradiction
    | large kb largeB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      exact .large _
    | rejected kb smallB second badB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      rw [Descriptor.size _ e.valid] at largeA
      exact False.elim ((Nat.not_lt.mpr smallB) largeA)
    | checked kb smallB second _ _ siteB visitB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      rw [Descriptor.size _ e.valid] at largeA
      exact False.elim ((Nat.not_lt.mpr smallB) largeA)
  | rejected ka smallA first badA =>
    cases right with
    | bytes kb =>
      have conflict := ka.symm.trans (same.item.trans kb)
      contradiction
    | large kb largeB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      rw [Descriptor.size _ e.valid] at largeB
      exact False.elim ((Nat.not_lt.mpr smallA) largeB)
    | rejected kb smallB second badB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      cases copy_trace first second same.pc
      exact .rejected ka kb smallA first second (same.decoder first second)
    | checked kb smallB second _ _ siteB visitB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      have conflict := (first.skipped badA).symm.trans siteB.ok
      contradiction
  | checked ka smallA first _ _ siteA visitA =>
    cases right with
    | bytes kb =>
      have conflict := ka.symm.trans (same.item.trans kb)
      contradiction
    | large kb largeB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      rw [Descriptor.size _ e.valid] at largeB
      exact False.elim ((Nat.not_lt.mpr smallA) largeB)
    | rejected kb smallB second badB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      have conflict := (second.skipped badB).symm.trans siteA.ok
      contradiction
    | checked kb smallB second _ _ siteB visitB =>
      cases Option.some.inj (ka.symm.trans (same.item.trans kb))
      cases copy_trace first second same.pc
      cases Option.some.inj (siteA.ok.symm.trans siteB.ok)
      dsimp only at visitB
      rw [← same.request] at visitB
      cases FilterRun.trace same.compare siteA siteB visitA visitB
      exact .checked ka kb smallA first second (same.decoder first second) _ _

end Discv5.NodesRecord.X86_64
