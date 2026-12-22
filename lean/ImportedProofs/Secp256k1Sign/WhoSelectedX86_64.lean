import ImportedProofs.Secp256k1Sign.WhoSelected
import ImportedProofs.Secp256k1Sign.WhoIdentityX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : Cpu} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha : Val} {d : UInt32} {g f auth owner : Authority} {a b : BorrowScope} {tr xs : List Event}

structure ScalarStart (a : BorrowScope) (auth : Authority) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (sha : Val) (d : UInt32) (g : Authority) (u : Cpu) : Prop where
  site : DrawKey l s i j u
  valid : i.layout.Valid i.send
  input : i.Valid
  w : waiting i = some j
  data : ∀ p, held i p → (byteView u.mem).read8 p = i.mem.read8 p
  stack : Within (Reseed.X86_64.privateStack u) i.layout.stack
  clear : PushClear s i
  address : canonical (target l s.rip .publicKey) = true
  exitIP : canonical (s.rip + 593) = true
  grant : Random.X86_64.Entry (target l s.rip .drawKey) sha d u g
  next : ∀ v xs, Drew l s i sha d g u v xs →
    CallResources (target l s.rip .publicKey) auth a (invokeSite l .publicKey v)
  rights : ∀ p, held i p → ¬(pointArea i).Contains p → a.protected p ∧ ¬auth.writable p

def Sampled (a : BorrowScope) (auth : Authority) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (sha : Val) (d : UInt32) (g : Authority) (env : Environment a) (tick : Nat)
    (u x y : Cpu) (xs tr : List Event) : Prop :=
  Drew l s i sha d g u x xs ∧
  PointCall l s i j (invokeSite l .publicKey x) ∧
  (∃ e : Entry (target l s.rip .publicKey) (invokeSite l .publicKey x) (keyContext i) a,
    e.authority = auth ∧ Return e env tick y tr) ∧
  let z := execute (block l (.test .key)) y
  z.rip = s.rip + (if (publicKey (ephemeral i)).isSome then 110 else 593) ∧
  Active s i j z ∧ Selected i j (byteView z.mem) (z.regs.get .rax)

theorem ScalarStart.point (h : ScalarStart a auth l s i j sha d g u)
    (draw : Drew l s i sha d g u x xs) :
    PointCall l s i j (invokeSite l .publicKey x) ∧
    ∀ p, held i p → (byteView (invokeSite l .publicKey x).mem).read8 p = (byteView x.mem).read8 p := by
  obtain ⟨active,pc⟩ := h.site.after draw.2.2.2
  have scratch := (loan h.valid h.w).scalar
  have off : ∀ n < 32, ∀ z < 8, i.layout.scratch.base + 13096 + BitVec.ofNat 64 n ≠
      s.regs.rsp - 64 + BitVec.ofNat 64 z :=
    fun n hn => h.clear _ (.inr (scratch.2 _ (caller_region_contains_offset _ scratch.1 n hn)))
  obtain ⟨call,mem⟩ := active.point pc draw.2.1 off h.address
  refine ⟨call,?_⟩
  intro p seen
  rw [mem,byteView_read,byteView_read,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact h.clear p seen

def ScalarStart.entry (h : ScalarStart a auth l s i j sha d g u) (draw : Drew l s i sha d g u x xs) :
    Entry (target l s.rip .publicKey) (invokeSite l .publicKey x) (keyContext i) a :=
  ⟨auth,h.next x xs draw,(h.point draw).1.bytes⟩

theorem ScalarStart.selected (h : ScalarStart a auth l s i j sha d g u) {env tick}
    (draw : Drew l s i sha d g u x xs) (key : Return (h.entry draw) env tick y tr) :
    Sampled a auth l s i j sha d g env tick u x y xs tr := by
  obtain ⟨call,same⟩ := h.point draw
  obtain ⟨pc,active,result,_⟩ := call.generated key h.exitIP h.rights
  exact ⟨draw,call,⟨_,rfl,key⟩,pc,active,Selected.of_draw result h.valid h.input h.w h.stack h.data
    draw.2.1 same⟩

private theorem across {p q : Val} (eq : p = q) (one : Entry p x (keyContext i) a)
    (two : Entry q y (keyContext k) b) (cpu : Init.X86_64.KeyCall.PublicEntry x y)
    (pub : ControlPublic i k) (w : waiting i = some j)
    (e : Environment a) (f : Environment b) (z r : Nat) :
    ∃ tr u v, Return one e z u tr ∧ Return two f r v tr ∧ tr.length ≤ budget := by
  subst q
  exact key_pair one two cpu pub w e f z r

theorem ScalarStart.pair (left : ScalarStart a auth l s i j sha d g u)
    (right : ScalarStart b owner l t k j sha d f v) (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (pub : ControlPublic i k) (e : Environment a) (o : Environment b) (z r : Nat) :
    ∃ x y x' y' xs tr, Sampled a auth l s i j sha d g e z u x y xs tr ∧
      Sampled b owner l t k j sha d f o r v x' y' xs tr ∧ tr.length ≤ budget := by
  obtain ⟨x,x',xs,one,two⟩ := left.site.pair right.site pub.toSearchPublic pc sp left.valid right.valid
    left.input right.input left.data right.data left.stack right.stack left.grant right.grant
  have same := (left.point one).1.together (right.point two).1 pub.toSearchPublic pc sp
  obtain ⟨tr,y,y',lft,rgt,lim⟩ := across (by rw [pc]) (left.entry one) (right.entry two)
    same pub left.w e o z r
  exact ⟨x,y,x',y',xs,tr,left.selected one lft,right.selected two rgt,lim⟩

end Discv5.OnWhoareyou.X86_64
