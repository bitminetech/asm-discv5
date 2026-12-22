import ImportedProofs.Secp256k1Sign.WhoSearchTextX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open Discv5.Random.X86_64 (countState output)
open Discv5.SendMessage (Within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Retains.random {base sha d auth tr} {site : Sample}
    (text : Retains W s u) (h : TextLoans W l s i) (valid : i.layout.Valid i.send)
    (stack : Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (src : u.regs.get .rdi = i.layout.state) (dst : output u = site.region i)
    (grant : Random.X86_64.Entry base sha d u auth)
    (run : Random.X86_64.Completed base sha d auth u v tr) : Retains W s v := by
  have keep := (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ grant run).1
  have count : countState u = i.layout.cursor := by unfold countState; rw [src]; rfl
  apply text.next
  intro q hit
  have free := h.separate q hit
  obtain ⟨cursor,_,buf⟩ := outside_held valid free.held
  exact keep q (fun z => free.stack (stack.2 _ z)) (count.symm ▸ cursor) (dst.symm ▸ buf site)

theorem Taken.text {site off sha d auth tr}
    (r : Taken l s i j site off sha d auth u v tr)
    (h : TextLoans W l s i) (text : Retains W s u) : Retains W s v :=
  text.random h r.start.kept.valid r.start.sub r.start.call.source r.start.call.dest
    r.start.grant r.run.1

def keyVisits (l : LinkLayout) (s : Cpu) (i : Input) (t u v : Cpu) : Visits :=
  searchVisits l s i t ++ callVisits l .drawKey (dispatch l i t) ++ callVisits l .publicKey u ++ [(.test .key,v)]

theorem Gate.loaded (x : Gate s i t) (wait : waiting i = some j)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (callVisits l .drawKey t) ∧ Retains W s (drawEntry l t) := by
  have ip : t.rip = s.rip + 51 := by rw [x.pc,wait];rfl
  obtain ⟨pc,_,_,mem,_⟩ := draw_key t x.live
  have pos : (execute (drawArgs .key) t).rip = s.rip + 77 := by rw [pc,ip,BitVec.add_assoc];rfl
  exact ⟨enter_loaded ip text pos (text.via mem),text.push h (x.draw wait (h.targets .drawKey)).2⟩

attribute [local irreducible] Loaded Retains callVisits invokeSite

theorem Checked.loaded {sha d g env tick tr ts auth}
    (x : Checked a scope auth l s i j sha d g env tick t u v xs ts tr)
    (o : AnswerEntry a scope auth l s i j sha d g) (h : TextLoans W l s i)
    (loan : ∀ q, W q → scope.protected q ∧ ¬auth.writable q) :
    Loaded W s (keyVisits l s i t u v) ∧ Retains W s (testedKey l v) := by
  obtain ⟨first,found⟩ := x.arrived.loaded o.opening h
  obtain ⟨second,entry⟩ := x.arrived.gate.loaded o.wait h found
  obtain ⟨draw,call,⟨e,eq,key⟩,_⟩ := x.sampled
  have start := x.start
  have drawn := entry.random (site := .key) h start.valid start.stack start.site.source start.site.dest
    start.grant draw.1
  obtain ⟨active,pc⟩ := start.site.after draw.2.2.2
  obtain ⟨ip,_,_,mem,_⟩ := public_key u active.live
  have pos : (execute publicArgs u).rip = s.rip + 96 := by rw [ip,pc,BitVec.add_assoc];rfl
  have third : Loaded W s (callVisits l .publicKey u) := enter_loaded pc drawn pos (drawn.via mem)
  have scratch := (OnWhoareyou.loan start.valid start.w).scalar
  have off : ∀ n < 32, ∀ z < 8, i.layout.scratch.base + 13096 + BitVec.ofNat 64 n ≠
      s.regs.rsp - 64 + BitVec.ofNat 64 z :=
    fun n hn => start.clear _ (.inr (scratch.2 _ (caller_region_contains_offset _ scratch.1 n hn)))
  obtain ⟨_,pushed⟩ := active.point pc draw.2.1 off start.address
  have done : Retains W s v := by
    apply (drawn.push h pushed).next
    intro q hit
    obtain ⟨visible,free⟩ := loan q hit
    exact key.ran.readOnly q visible (by rw [eq]; exact free)
  obtain ⟨_,_,_,_,tested,_⟩ := key_return l s.rip call.back start.exitIP key
  refine ⟨((first.append second).append third).append
    (Loaded.single (b := .test .key) (key.post.continuation.trans call.back) done),?_⟩
  exact done.via tested

end Discv5.OnWhoareyou.X86_64
