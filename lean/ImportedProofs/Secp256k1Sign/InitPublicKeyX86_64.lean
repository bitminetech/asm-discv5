import ImportedProofs.Secp256k1Sign.InitSupplierKey
import ImportedProofs.Secp256k1Sign.InitKeyPairX86_64
import ImportedProofs.Secp256k1Sign.InitPacked

namespace Discv5.Init.X86_64.KeyCall

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView byteView_read ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.X86_64
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

variable {p : Val} {s t : Cpu} {a b : Config} {left right : BorrowScope}

structure PublicEntry (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

structure CallResources (p : Val) (auth : Authority) (sc : BorrowScope) (s : Cpu) : Prop where
  entry : Crypto.Secp256k1.PublicKey.X86_64.Entry p auth s
  placement : Placement p auth s
  literals : TableValues p s
  extents : AffineCodeExtents p
  rights : ScopedAuthority sc auth
  code : ∀ r j, j < byteLength ((family p).bytes r) →
    sc.protected ((family p).address r + BitVec.ofNat 64 j)
  output : ∀ i : Fin 33, sc.protected (s.regs.get .rsi + BitVec.ofNat 64 i.val)
  outside : ∀ r (u : Cpu), u.rip = s.mem.readSize .q (s.regs.get .rsp) →
    Crypto.X86_64.FieldReplay.fetch ((family p).decoder r) ((family p).bytes r)
      ((family p).address r) u = none

structure Entry (p : Val) (s : Cpu) (a : Config) (scope : BorrowScope) where
  authority : Authority
  resources : CallResources p authority scope s
  bytes : octets (byteView s.mem) (s.regs.get .rdi) 32 = a.key.toList

theorem Entry.scalar (h : Entry p s a left) : inputValue s = ofBytesBE a.key.toList :=
  SupplierKey.key_value h.bytes

theorem Entry.validity (h : Entry p s a left) (k : Entry p t b right) (pub : a.scalar.isSome = b.scalar.isSome) :
    valid (inputValue s) = valid (inputValue t) := by
  rw [h.scalar,k.scalar,SupplierKey.valid_key,SupplierKey.valid_key,pub]

def budget := nativeBound

private theorem Entry.before_return {u v : Cpu} {tr} (h : Entry p s a left)
    (run : LinkedReplay (family p) h.authority u tr v) :
    ∀ event ∈ tr, event.1 ≠ s.mem.readSize .q (s.regs.get .rsp) := by
  induction run with
  | nil => simp
  | @step before after r op tail data live fetched form events grants rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | earlier
    · intro atReturn
      rw [h.resources.outside r before atReturn] at fetched
      contradiction
    · exact ih e earlier

structure ObservableReturn (p : Val) (auth : Authority) {sc : BorrowScope}
    (env : Environment sc) (tick : Nat) (s t : Cpu) (tr : List Event) : Prop where
  schedule : LinkedSchedule (family p) auth env tick s tr t
  first : ∀ e ∈ tr, e.1 ≠ s.mem.readSize .q (s.regs.get .rsp)
  accesses : ∀ e ∈ tr, CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2)
  platform : platformState t = platformState s
  readOnly : ∀ q, sc.protected q → ¬ auth.writable q → t.mem.read q = s.mem.read q

structure Post (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  continuation : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

structure Return (h : Entry p s a left) (env : Environment left) (tick : Nat)
    (out : Cpu) (tr : List Event) : Prop where
  ran : ObservableReturn p h.authority env tick s out tr
  post : Post s out
  result : match a.keyResult with
    | none => out.regs.get .rax = 4
    | some key => out.regs.get .rax = 0 ∧
        compressedAt (byteView out.mem) (s.regs.get .rsi) = key.data.toList

theorem Entry.finish (h : Entry p s a left) (env : Environment left) (tick : Nat) {out tr}
    (run : LinkedReplay (family p) h.authority s tr out)
    (post : NativeResult s out) : ∃ t, Return h env tick t tr := by
  obtain ⟨mem,ran,held⟩ := run.scheduled env h.resources.rights h.resources.code tick s.mem
    (KeepsBorrowed.refl _ _)
  refine ⟨{out with mem := mem},⟨?_,h.before_return run,run.borrowed_accesses h.resources.rights,
    run.keeps_platform,fun q hit off => (held q hit).trans (run.keeps_unwritable q off)⟩,
    ⟨post.live,post.stack,post.returns,post.saved⟩,?_⟩
  · cases s
    exact ran
  · have key := SupplierKey.reference_key a
    rw [← h.scalar] at key
    rw [← key]
    have status := post.status
    have data := post.output
    unfold OutputMatches at data
    cases ok : derive (inputValue s) with
    | none =>
      rw [ok] at status
      exact status
    | some v =>
      rw [ok] at status data
      refine ⟨status,?_⟩
      rw [compress_octets]
      have bytes : octets (byteView mem) (s.regs.get .rsi) 33 = v.toList := by
        apply SupplierKey.read_key
        intro i
        rw [byteView_read]
        exact (held _ (h.resources.output i)).trans (data i)
      simpa only [Vector.toList_toArray] using bytes

theorem pair_validity (h : Entry p s a left) (k : Entry p t b right) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : PublicEntry s t) (envS : Environment left) (envT : Environment right)
    (tickS tickT : Nat) :
    ∃ tr u v, Return h envS tickS u tr ∧ Return k envT tickT v tr ∧ tr.length ≤ budget := by
  have same := h.validity k pub
  suffices ∃ u v tr, LinkedReplay (family p) h.authority s tr u ∧
      LinkedReplay (family p) k.authority t tr v ∧ NativeResult s u ∧ NativeResult t v ∧
      tr.length ≤ nativeBound by
    obtain ⟨u,v,tr,l,r,x,y,bound⟩ := this
    obtain ⟨u',l'⟩ := h.finish envS tickS l x
    obtain ⟨v',r'⟩ := k.finish envT tickT r y
    exact ⟨tr,u',v',l',r',bound⟩
  cases ok : valid (inputValue s) with
  | false =>
    obtain ⟨tr,l,r,x,y,size⟩ := Supplier.reject_bounded h.resources.entry k.resources.entry
      cpu.stack cpu.input ok (same.symm.trans ok)
    exact ⟨_,_,tr,l,r,x,y,size⟩
  | true =>
    exact Supplier.accept_bounded h.resources.entry k.resources.entry h.resources.placement
      k.resources.placement h.resources.literals k.resources.literals h.resources.extents
      cpu.stack cpu.input cpu.output ok (same.symm.trans ok)

theorem pair (h : Entry p s a left) (k : Entry p t b right) (pub : Public a b)
    (cpu : PublicEntry s t) (envS : Environment left) (envT : Environment right)
    (tickS tickT : Nat) :
    ∃ tr u v, Return h envS tickS u tr ∧ Return k envT tickT v tr ∧ tr.length ≤ budget :=
  pair_validity h k pub.validity cpu envS envT tickS tickT

end Discv5.Init.X86_64.KeyCall
