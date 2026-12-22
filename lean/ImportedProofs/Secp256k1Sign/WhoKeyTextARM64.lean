import ImportedProofs.Secp256k1Sign.WhoSearchTextARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 49000
set_option maxHeartbeats 650000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open Discv5.Random.ARM64 (callerStackRegion callerCounterRegion callerOutputRegion)
open Discv5.SendMessage (Within)
open Crypto.Secp256k1.PublicKey.ARM64 (frame)

theorem Retains.random {base sha copy calls tr} {site : Sample}
    (text : Retains W s u) (h : TextLoans W l s i) (valid : i.layout.Valid i.send)
    (stack : Within (callerStackRegion u) i.layout.stack)
    (src : u.readReg64 .x0 = i.layout.state) (dst : callerOutputRegion u = site.region i)
    (grant : Random.ARM64.Entry base sha copy calls u)
    (run : Random.ARM64.Completed base sha copy calls u v tr) : Retains W s v := by
  have keep := (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ grant run).1
  have count : callerCounterRegion u = i.layout.cursor := by
    unfold callerCounterRegion
    rw [src]
    rfl
  apply text.next
  intro q hit
  have free := h.separate q hit
  obtain ⟨cursor,_,buf⟩ := outside_held valid free.held
  exact keep q (fun z => free.stack (stack.2 _ z)) (count.symm ▸ cursor) (dst.symm ▸ buf site)

theorem Taken.text {site off sha copy calls tr}
    (a : Taken l s i j site off sha copy calls u v tr)
    (h : TextLoans W l s i) (text : Retains W s u) : Retains W s v :=
  text.random h a.start.kept.valid a.start.sub a.start.call.source a.start.call.dest
    a.start.grant a.run.1

def keyVisits (l : LinkLayout) (s : State) (i : Input) (t u v : State) : Visits :=
  searchVisits l s i t ++ enter l .drawKey (dispatch l i t) ++ enter l .publicKey u ++ [(.test .key,v)]

attribute [local irreducible] Loaded Retains enter

theorem Checked.loaded {sha copy calls tr ts}
    (a : Checked l s i j sha copy calls t u v xs ts tr)
    (o : AnswerEntry l s i j sha copy calls) (h : TextLoans W l s i) :
    Loaded W s (keyVisits l s i t u v) ∧ Retains W s (testedKey l v) := by
  obtain ⟨first,found⟩ := a.arrived.loaded o.opening h
  obtain ⟨second,entry⟩ := a.arrived.gate.loaded l o.wait found (o.access _ _ a.arrived).1
  obtain ⟨draw,point,key,test,_⟩ := a.sampled
  have drawn := entry.random h o.opening.valid a.start.stack a.start.site.source a.start.site.dest
    a.start.grant draw.1
  have pc : u.pc = s.pc + 88 := draw.2.2.2.1.trans a.start.site.back
  have pos : (runDecoded publicArgs u).pc = s.pc + 104 := by rw [(public_key u).1,pc,BitVec.add_assoc];rfl
  have third : Loaded W s (enter l .publicKey u) :=
    enter_loaded pc drawn pos (drawn.via (public_key u).2.2.1)
  have stack := (a.start.next _ _ draw).2
  have dst : Crypto.Secp256k1.PublicKey.ARM64.output (invokeSite l .publicKey u) = pointArea i := by
    rw [Crypto.Secp256k1.PublicKey.ARM64.output,point.output]
    rfl
  have entered := drawn.via (u := invokeSite l .publicKey u) (a.start.point draw).2
  have done : Retains W s v := by
    apply entered.next
    intro q hit
    have free := h.separate q hit
    have out := (outside_held o.opening.valid free.held).2.1
    rw [← dst] at out
    exact key.frame q (fun z => z.elim (fun y => free.stack (stack.2 _ y)) out)
  unfold keyVisits
  refine ⟨((first.append second).append third).append
    (Loaded.single (b := .test .key) (key.pc.trans point.back) done),?_⟩
  exact done.setPC test

end Discv5.OnWhoareyou.ARM64
