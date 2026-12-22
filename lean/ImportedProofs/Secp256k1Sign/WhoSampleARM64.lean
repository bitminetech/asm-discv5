import ImportedProofs.Secp256k1Sign.WhoDrewARM64
import ImportedProofs.Secp256k1Sign.WhoLateDrawARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}

def SampleRun (site : Sample) (l : LinkLayout) (s : State) (i : Input) (sha copy : BitVec 64) (calls : BranchWords)
    (u t : State) (events : List InstructionObservation) : Prop :=
  Completed (target l s.pc site.edge) sha copy calls u t events ∧
  site.Effect i (held i) (callerStackRegion u) u.mem t.mem ∧
  Generator t.mem i.layout i.send (site.next i) ∧
  (t.pc = u.readReg64 .lr ∧ ModeledCPUABI u t ∧ t.status = .Running)

theorem SampleCall.run {sha copy calls} (h : SampleCall l s i j site off u)
    (valid : i.layout.Valid i.send)
    (start : Generator u.mem i.layout i.send (site.before i))
    (sub : Within (callerStackRegion u) i.layout.stack)
    (entry : Entry (target l s.pc site.edge) sha copy calls u) :
    ∃ t events, SampleRun site l s i sha copy calls u t events := by
  have g := start
  obtain ⟨t,events,path,eff,abi⟩ :=
    invoke_draw (held := held i) (site := site) g h.source h.dest entry
  exact ⟨t,events,path,eff,eff.generator valid sub g,abi⟩

theorem SampleCall.pair {sha copy calls} (a : SampleCall l s i j site off u) (b : SampleCall l t k j site off v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (va : i.layout.Valid i.send) (vb : k.layout.Valid k.send)
    (left : Generator u.mem i.layout i.send (site.before i))
    (right : Generator v.mem k.layout k.send (site.before k))
    (sa : Within (callerStackRegion u) i.layout.stack)
    (sb : Within (callerStackRegion v) k.layout.stack)
    (ea : Entry (target l s.pc site.edge) sha copy calls u) (eb : Entry (target l t.pc site.edge) sha copy calls v) :
    ∃ x y events, SampleRun site l s i sha copy calls u x events ∧ SampleRun site l t k sha copy calls v y events := by
  obtain ⟨x,xs,one⟩ := a.run va left sa ea
  obtain ⟨y,ys,two⟩ := b.run vb right sb eb
  have stack : u.sp = v.sp := by rw [a.stack,b.stack,sp]
  have link : u.readReg64 .lr = v.readReg64 .lr := by rw [a.back,b.back,pc]
  have first := one.1
  rw [pc] at first ea
  have same := draw_trace (site := site) pub a.source b.source a.dest b.dest stack link ea eb first two.1
  exact ⟨x,y,xs,one,same.symm ▸ two⟩

theorem SampleCall.after (h : SampleCall l s i j site off u)
    (out : v.pc = u.readReg64 .lr ∧ ModeledCPUABI u v ∧ v.status = .Running) :
    Sending s i j v ∧ v.pc = s.pc + off := by
  obtain ⟨pc,abi,live⟩ := out
  exact ⟨⟨abi.stack.trans h.stack,live,(congrFun abi.nonvolatile 1).trans h.slot,
    (congrFun abi.nonvolatile 2).trans h.state,(congrFun abi.nonvolatile 10).trans h.work,
    (congrFun abi.nonvolatile 3).trans h.header,(congrFun abi.nonvolatile 4).trans h.chosen⟩,
    pc.trans h.back⟩

end Discv5.OnWhoareyou.ARM64
