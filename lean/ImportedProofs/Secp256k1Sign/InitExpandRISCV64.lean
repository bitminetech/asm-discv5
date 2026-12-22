import ImportedProofs.Secp256k1Sign.InitSupplierRISCV64

namespace Discv5.Init.RISCV64.Expand

open Crypto.RISCV64 (CPU Addr Reg Access memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (frameSlot ScopedPermissions)
open Crypto.Secp256k1
open Crypto.Secp256k1.Decompress.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

structure CallableEntry (s : CPU) : Prop where
  invocation : Invocation s.pc s
  codeExtent : ∀ r, (codeRegion s.pc r).Valid
  fetch : ∀ r, s.mem.canExec (codeRegion s.pc r).base (codeRegion s.pc r).bytes = true
  outLink : ∀ r (u : CPU), u.pc = s.reg 1 → (imagesAt s.pc).fetch r u = none

structure Input (s : CPU) (d : Fn) : Prop where
  key : Encoded s.mem (s.reg 10) d
  entry : CallableEntry s

structure Together (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2 = t.reg 2
  source : s.reg 10 = t.reg 10
  destination : s.reg 11 = t.reg 11
  link : s.reg 1 = t.reg 1

structure Post (s out : CPU) (d : Fn) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  ok : out.reg 10 = 0#64
  bytes : octets out.mem (s.reg 11) 64 = rawPoint d

structure Return (s out : CPU) (d : Fn) (events : List (List Access)) : Prop extends Post s out d where
  run : Replay (imagesAt s.pc) s events out
  bound : events.length ≤ stepBound
  access : ∀ p, ScopedPermissions p s.mem → ∀ e ∈ events, ∀ a ∈ e, CallAccess p (memoryEvent a)
  frame : ∀ p, ¬ (stackBuffer s).Contains p → ¬ (outputBuffer s).Contains p → out.mem.cells p = s.mem.cells p

variable {s t : CPU} {d e : Fn} {a b : Config}

attribute [local irreducible] LiftX.lift LiftX.bytesAt Decompress.reference

theorem Input.finish (h : Input s d) (valid : a.scalar = some d)
    {u tr} (ran : Replay (imagesAt s.pc) s tr (execute leave u))
    (done : Finished s.pc s u) (size : tr.length ≤ stepBound) :
    Return s (execute leave u) d tr := by
  obtain ⟨v,eq,raw⟩ := SupplierPoint.recovered_bytes h.key valid
  have result := done.before.value
  have ref : Decompress.reference (inputBytes s) = some v := eq
  rw [agrees,ref,Decompress.matchesOutput] at result
  have post := done.after
  refine ⟨⟨post.pc,post.stack,post.restored,keeps_platform ran h.entry.invocation.code,
    post.status.trans result.1,?_⟩,ran,size,fun _ => ran.borrowed_accesses,?_⟩
  · rw [post.memory]
    exact (SupplierPoint.read_output v result.2).trans raw
  · rw [post.memory]
    exact done.before.unchanged

theorem Input.run (h : Input s d) (valid : a.scalar = some d) :
    ∃ tr out, Return s out d tr := by
  obtain ⟨u,tr,path,post,bound⟩ := h.entry.invocation.full
  exact ⟨tr,_,h.finish valid path post bound⟩

theorem pair (h : Input s d) (k : Input t e) (pub : Public a b)
    (l : a.scalar = some d) (r : b.scalar = some e) (cpu : Together s t) :
    ∃ tr u v, Return s u d tr ∧ Return t v e tr := by
  have same : SamePublic s t := ⟨cpu.sp,cpu.source,cpu.destination,
    SupplierPoint.same_input h.key k.key pub l r,cpu.link⟩
  obtain ⟨bytes,eq,_⟩ := SupplierPoint.recovered_bytes h.key l
  have ref : Decompress.reference (inputBytes s) = some bytes := eq
  rw [Decompress.reference_eq] at ref
  cases ok : LiftX.lift (inputBytes s) with
  | none => rw [ok] at ref;cases ref
  | some point =>
    have other := k.entry.invocation
    rw [← cpu.pc] at other
    obtain ⟨u,v,tr,left,right,x,y,bound⟩ := paired_valid h.entry.invocation other same ok
    rw [cpu.pc] at right y
    exact ⟨tr,_,_,h.finish l left x bound,k.finish r right y bound⟩

end Discv5.Init.RISCV64.Expand
