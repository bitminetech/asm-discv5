import Proofs.Discv5DeriveKeysX86_64SupplierUnique
import Proofs.Discv5DeriveKeysX86_64PeerTrace

namespace Discv5.DeriveKeys.Supplier.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.Secp256k1.ECDH.X86_64
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.DeriveKeys.X86_64 (AtECDH LinkLayout Layout Public)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] initialKey expected

variable {base link : Val} {s t u v : Cpu} {a : Authority} {xs ys : List Event}

theorem inside {r : Crypto.Secp256k1.ECDH.X86_64.Image} {i : Instr}
    (known : loaded ((family base).bytes r) ((family base).address r) s)
    (fetched : fetch ((family base).decoder r) ((family base).bytes r) ((family base).address r) s = some i) :
    (s.rip - base).toNat < 0x2228 := by
  obtain ⟨off, eq, fit, _⟩ := Discv5Peer.checked_fetch known fetched
  have := Discv5Peer.bounds r
  omega

theorem unique (outside : 0x2228 ≤ (link - base).toNat)
    (code : ∀ r, CodeAuthority ((family base).bytes r) ((family base).address r) a)
    (loadedAt : ∀ r, loaded ((family base).bytes r) ((family base).address r) s)
    (first : LinkedReplay (family base) a s xs u) (left : u.rip = link)
    (second : LinkedReplay (family base) a s ys v) (right : v.rip = link) :
    xs = ys ∧ u = v := by
  induction first generalizing ys with
  | nil =>
    cases second with
    | nil => exact ⟨rfl,rfl⟩
    | @step s _ r _ _ _ _ fetched =>
      exact (Nat.not_lt_of_ge outside (left ▸ inside (loadedAt r) fetched)).elim
  | @step s _ r i _ data live found form seen grant _ ih =>
    cases second with
    | nil => exact (Nat.not_lt_of_ge outside (right ▸ inside (loadedAt r) found)).elim
    | @step _ _ q _ _ _ _ other _ observed _ rest =>
      obtain ⟨rfl,obs⟩ := Discv5Peer.key_fetch_unique (loadedAt r) (loadedAt q) found other
      cases Option.some.inj (seen.symm.trans (obs.trans observed))
      have head : LinkedReplay (family base) a s [(s.rip,i,data)] (step i s) :=
        .step (r := r) live found form seen grant (.nil _)
      obtain ⟨eq,out⟩ := ih (fun j => head.keeps_code ⟨(code j).code,(code j).separate⟩ (loadedAt j)) left rest
      exact ⟨congrArg (List.cons _) eq,out⟩

theorem paired_returns {layout : LinkLayout} (c d : Call base)
    (left : AtECDH layout s c.cpu) (right : AtECDH layout t d.cpu)
    (ls : Layout s) (lt : Layout t) (h : Public s t)
    (first : LinkedReplay (family base) c.authority c.cpu xs u) (outA : NativeResult c.cpu u)
    (second : LinkedReplay (family base) d.authority d.cpu ys v) (outB : NativeResult d.cpu v) :
    xs = ys := by
  obtain ⟨pk,sk⟩ := arguments left ls
  obtain ⟨pk2,tk⟩ := arguments right lt
  have publicEntry : Discv5Peer.PublicEntry c.cpu d.cpu := by
    constructor
    · rw [left.stack,right.stack,h.frame]
    · rw [left.publicKey,right.publicKey,h.pointers]
    · rw [left.privateKey,right.privateKey,h.pointers]
    · rw [left.out,right.out,h.workspace]
    · exact pk.trans (h.disclosure.peer.trans pk2.symm)
  obtain ⟨_,_,_,one,two,l,r⟩ := Discv5Peer.peer_paths c d publicEntry (by
    rw [pk,sk,tk]
    exact after_peer h.disclosure)
  have apart {a b : Cpu} (e : AtECDH layout a b) (pc : b.rip = base) :
      0x2228 ≤ (returnPC b - base).toNat := by
    have delta (x y z : Val) : x + y - (x + z) = y - z := by bv_omega
    rw [e.link,← pc,e.pc,delta]
    cases layout <;> decide +kernel
  exact (unique (apart left c.entry.pc) c.entry.executable c.entry.code first outA.returns one l).1.trans
    (unique (apart right d.entry.pc) d.entry.executable d.entry.code two r second outB.returns).1

end Discv5.DeriveKeys.Supplier.X86_64
