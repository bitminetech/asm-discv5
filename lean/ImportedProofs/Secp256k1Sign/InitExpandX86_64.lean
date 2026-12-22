import ImportedProofs.Secp256k1Sign.InitSupplierX86_64

namespace Discv5.Init.X86_64.Expand

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event ReportedAccess byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Secp256k1
open Crypto.Secp256k1.Decompress.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

def returnPC (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)
def scope (s : Cpu) := borrowScope s.rip s

def Outside (s : Cpu) := ∀ r (u : Cpu), u.rip = returnPC s →
  Crypto.X86_64.FieldReplay.fetch ((family s.rip).decoder r) ((family s.rip).bytes r)
    ((family s.rip).address r) u = none

structure Input (s : Cpu) (d : Fn) (a : Authority) : Prop where
  key : Encoded (byteView s.mem) (s.regs.get .rdi) d
  entry : Invocation s.rip a s
  rights : ScopedAuthority (scope s) a
  outside : Outside s

structure Together (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  source : s.regs.get .rdi = t.regs.get .rdi
  destination : s.regs.get .rsi = t.regs.get .rsi
  back : returnPC s = returnPC t

structure Post (s t : Cpu) : Prop where
  live : t.ms = none
  sp : t.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : t.rip = returnPC s
  registers : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬ (stackBuffer s).Contains p → ¬ (outputBuffer s).Contains p →
    (byteView t.mem).read8 p = (byteView s.mem).read8 p

structure Return (s t : Cpu) (d : Fn) (a : Authority) (tr : List Event) : Prop where
  run : LinkedReplay (family s.rip) a s tr t
  post : Post s t
  first : ∀ event ∈ tr, event.1 ≠ returnPC s
  access : ∀ e ∈ tr, CallAccess (scope s) (ReportedAccess e.1 e.2.1 e.2.2)
  bound : tr.length ≤ stepBound
  ok : t.regs.get .rax = 0
  bytes : octets (byteView t.mem) (s.regs.get .rsi) 64 = rawPoint d

private theorem Input.before_return {s u v : Cpu} {a : Authority} {d tr} (h : Input s d a)
    (run : LinkedReplay (family s.rip) a u tr v) :
    ∀ event ∈ tr, event.1 ≠ returnPC s := by
  induction run with
  | nil => simp
  | @step before after r op tail data live fetched form events grants rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | earlier
    · intro atReturn
      rw [h.outside r before atReturn] at fetched
      contradiction
    · exact ih e earlier

variable {s t : Cpu} {d e : Fn} {a b : Config} {p q : Authority}

attribute [local irreducible] LiftX.lift LiftX.bytesAt Decompress.reference

theorem Input.finish (h : Input s d p) (valid : a.scalar = some d)
    {u tr} (ran : LinkedReplay (family s.rip) p s tr (execute leave u))
    (done : Finished s.rip s u) (size : tr.length ≤ stepBound) :
    Return s (execute leave u) d p tr := by
  obtain ⟨v,eq,raw⟩ := SupplierPoint.recovered_bytes h.key valid
  have result := done.before.value
  have ref : Decompress.reference (inputBytes s) = some v := eq
  rw [agrees,ref,Decompress.matchesOutput] at result
  have post := done.after
  refine ⟨ran,⟨post.live,post.stack,post.pc,post.restored,?_⟩,
    h.before_return ran,ran.borrowed_accesses h.rights,size,
    post.status.trans result.1,?_⟩
  · rw [post.memory]
    intro q st dst
    exact Crypto.ARM64.Imported.read8_of_cell q (done.before.unchanged q st dst)
  · rw [post.memory]
    exact (SupplierPoint.read_output v result.2).trans raw

theorem Input.run (h : Input s d p) (valid : a.scalar = some d) :
    ∃ tr out, Return s out d p tr := by
  obtain ⟨u,tr,path,post,bound⟩ := h.entry.full
  exact ⟨tr,_,h.finish valid path post bound⟩

theorem pair (h : Input s d p) (k : Input t e q) (pub : Public a b)
    (l : a.scalar = some d) (r : b.scalar = some e) (cpu : Together s t) :
    ∃ tr u v, Return s u d p tr ∧ Return t v e q tr := by
  have same : SamePublic s t := ⟨cpu.stack,cpu.source,cpu.destination,
    SupplierPoint.same_input h.key k.key pub l r,cpu.back⟩
  obtain ⟨bytes,eq,_⟩ := SupplierPoint.recovered_bytes h.key l
  have ref : Decompress.reference (inputBytes s) = some bytes := eq
  rw [Decompress.reference_eq] at ref
  cases ok : LiftX.lift (inputBytes s) with
  | none => rw [ok] at ref;cases ref
  | some point =>
    have other := k.entry
    rw [← cpu.pc] at other
    obtain ⟨u,v,tr,left,right,x,y,bound⟩ := paired_valid h.entry other same ok
    rw [cpu.pc] at right y
    exact ⟨tr,_,_,h.finish l left x bound,k.finish r right y bound⟩

end Discv5.Init.X86_64.Expand
