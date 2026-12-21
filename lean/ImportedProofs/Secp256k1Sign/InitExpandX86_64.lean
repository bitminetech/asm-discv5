import ImportedProofs.Secp256k1Sign.InitEncoded
import ImportedProofs.Secp256k1Decompress.X86_64.Baseline

namespace Discv5.Init.X86_64.Expand

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported
open Secp256k1Decompress.X86_64
open Secp256k1LiftX.X86_64 (returnPC)
open Secp256k1LiftX (liftX)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 25000
set_option maxHeartbeats 1900000

structure Input (s : Cpu) (d : Fn) (a : Authority) : Prop where
  key : Encoded (byteView s.mem) (s.regs.get .rdi) d
  entry : Entry s a
  rights : ScopedAuthority (scope s) a

structure Together (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  source : s.regs.get .rdi = t.regs.get .rdi
  destination : s.regs.get .rsi = t.regs.get .rsi
  back : returnPC s = returnPC t

structure Return (s t : Cpu) (d : Fn) (a : Authority) (tr : List Event) : Prop where
  run : LinkedReplay (family s.rip) a s tr t
  post : ∃ point, Accepted s t point
  first : ∀ event ∈ tr, event.1 ≠ returnPC s
  access : ∀ e ∈ tr, CallAccess (scope s) (ReportedAccess e.1 e.2.1 e.2.2)
  bound : tr.length ≤ maxSteps
  bytes : outputAt s t = rawPoint d

variable {s t : Cpu} {d e : Fn} {a b : Config} {p q : Authority}

theorem Input.values (h : Input s d p) : inputTag s = tag d ∧ inputX s = xCoord d := by
  have data := h.key.values
  rw [byteView_read] at data
  exact ⟨data.1,data.2.2⟩

theorem pair (h : Input s d p) (k : Input t e q) (pub : Public a b)
    (l : a.scalar = some d) (r : b.scalar = some e) (cpu : Together s t) :
    ∃ tr u v, Return s u d p tr ∧ Return t v e q tr := by
  obtain ⟨tagEq,xEq,rawEq⟩ := pub.same_point l r
  have same : SamePublic s t := ⟨cpu.pc,cpu.stack,cpu.source,cpu.destination,cpu.back,
    h.values.1.trans (tagEq.trans k.values.1.symm),
    h.values.2.trans (xEq.trans k.values.2.symm)⟩
  obtain ⟨pt,ok,data⟩ := lifted l
  have valid : liftX (inputTag s) (inputX s) = some pt := by rw [h.values.1,h.values.2,ok]
  have good : liftX (inputTag t) (inputX t) = some pt := by rw [← same.tag,← same.coordinate,valid]
  obtain ⟨u,tr,w,x,bound,i⟩ := h.entry.accept h.rights valid
  obtain ⟨v,other,z,y,_,j⟩ := k.entry.accept k.rights good
  rw [← same.accept_trace h.entry k.entry h.rights k.rights i j] at z
  exact ⟨tr,u,v,⟨w,⟨pt,x⟩,h.entry.before_return w,w.borrowed_accesses h.rights,bound,x.result.trans data⟩,
    ⟨z,⟨pt,y⟩,k.entry.before_return z,z.borrowed_accesses k.rights,bound,y.result.trans (data.trans rawEq)⟩⟩

end Discv5.Init.X86_64.Expand
