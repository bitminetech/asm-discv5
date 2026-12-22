import ImportedProofs.Secp256k1Sign.WhoGeneratedARM64
import ImportedProofs.Secp256k1Sign.WhoEntropy

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

def Drew (l : LinkLayout) (s : State) (i : Input) (sha copy : BitVec 64) (calls : BranchWords)
    (u t : State) (events : List InstructionObservation) : Prop :=
  Completed (target l s.pc .drawKey) sha copy calls u t events ∧
  Sample.key.Effect i (held i) (callerStackRegion u) u.mem t.mem ∧
  Generator t.mem i.layout i.send (afterKey i) ∧
  (t.pc = u.readReg64 .lr ∧ ModeledCPUABI u t ∧ t.status = .Running)

theorem DrawKey.run {sha copy calls} (h : DrawKey l s i j u)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (start : ∀ p, held i p → u.mem.read8 p = i.mem.read8 p)
    (sub : Within (callerStackRegion u) i.layout.stack)
    (entry : Entry (target l s.pc .drawKey) sha copy calls u) :
    ∃ t events, Drew l s i sha copy calls u t events := by
  have g := entropy_start valid input start
  obtain ⟨t,events,path,eff,abi⟩ :=
    invoke_draw (held := held i) (site := .key) g h.source h.dest entry
  exact ⟨t,events,path,eff,eff.generator valid sub g,abi⟩

theorem DrawKey.pair {sha copy calls} (a : DrawKey l s i j u) (b : DrawKey l t k j v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (va : i.layout.Valid i.send) (vb : k.layout.Valid k.send) (ia : i.Valid) (ib : k.Valid)
    (left : ∀ p, held i p → u.mem.read8 p = i.mem.read8 p)
    (right : ∀ p, held k p → v.mem.read8 p = k.mem.read8 p)
    (sa : Within (callerStackRegion u) i.layout.stack)
    (sb : Within (callerStackRegion v) k.layout.stack)
    (ea : Entry (target l s.pc .drawKey) sha copy calls u) (eb : Entry (target l t.pc .drawKey) sha copy calls v) :
    ∃ x y events, Drew l s i sha copy calls u x events ∧ Drew l t k sha copy calls v y events := by
  obtain ⟨x,xs,one⟩ := a.run va ia left sa ea
  obtain ⟨y,ys,two⟩ := b.run vb ib right sb eb
  have stack : u.sp = v.sp := by rw [a.stack,b.stack,sp]
  have link : u.readReg64 .lr = v.readReg64 .lr := by rw [a.back,b.back,pc]
  have first := one.1
  rw [pc] at first ea
  have same := draw_trace (site := .key) pub a.source b.source a.dest b.dest stack link ea eb first two.1
  exact ⟨x,y,xs,one,same.symm ▸ two⟩

end Discv5.OnWhoareyou.ARM64
