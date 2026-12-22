import ImportedProofs.Secp256k1Sign.WhoSampleKeepARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}




variable {sha copy : BitVec 64} {calls : BranchWords} {tr : List InstructionObservation}

structure SampleStart (l : LinkLayout) (s : State) (i : Input) (j : Nat) (site : Sample)
    (off : BitVec 64) (sha copy : BitVec 64) (calls : BranchWords) (u : State) : Prop where
  call : SampleCall l s i j site off u
  kept : Intact s i u
  sub : Within (callerStackRegion u) i.layout.stack
  grant : Entry (target l s.pc site.edge) sha copy calls u
  generator : Generator u.mem i.layout i.send (site.before i)

structure Taken (l : LinkLayout) (s : State) (i : Input) (j : Nat) (site : Sample)
    (off : BitVec 64) (sha copy : BitVec 64) (calls : BranchWords) (u v : State) (tr : List InstructionObservation) : Prop where
  start : SampleStart l s i j site off sha copy calls u
  run : SampleRun site l s i sha copy calls u v tr
  kept : Intact s i v
  active : Sending s i j v
  pc : v.pc = s.pc + off

theorem SampleStart.take (h : SampleStart l s i j site off sha copy calls u)
    (run : SampleRun site l s i sha copy calls u v tr) :
    Taken l s i j site off sha copy calls u v tr := by
  obtain ⟨active,ip⟩ := h.call.after run.2.2.2
  exact ⟨h,run,h.kept.sample h.call h.sub h.grant run,active,ip⟩

theorem SampleStart.pair (a : SampleStart l s i j site off sha copy calls u)
    (b : SampleStart l t k j site off sha copy calls v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) :
    ∃ x y tr, Taken l s i j site off sha copy calls u x tr ∧ Taken l t k j site off sha copy calls v y tr := by
  obtain ⟨x,y,tr,left,right⟩ := a.call.pair b.call pub pc sp a.kept.valid b.kept.valid
    a.generator b.generator a.sub b.sub a.grant b.grant
  exact ⟨x,y,tr,a.take left,b.take right⟩

end Discv5.OnWhoareyou.ARM64
