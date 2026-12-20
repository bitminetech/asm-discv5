import ImportedProofs.Secp256k1Sign.SupplierMemory
import Proofs.Secp256k1Sign.RISCVEqual

namespace Discv5.Imported.Secp256k1Sign.Supplier.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference

variable {base}

def Answers (c : SailCall base) (x : IDSign.Input) (out : Crypto.RISCV64.CPU) : Prop :=
  Writes c.cpu.mem out.mem (c.cpu.reg 12) (out.reg 10) (IDSign.reference x)

theorem answer {c : SailCall base} {x : IDSign.Input} {env events out}
    (input : IdentityInput (entryKey c.cpu) (entryHash c.cpu) x)
    (run : c.Execution env events out) : Answers c x out := by
  have post := run.2.2.1
  have a : Agrees (expected c.cpu) (IDSign.reference x) := by
    rw [expected]
    exact input.agrees
  exact writes a post.status post.unchanged post.length post.byte

theorem paired (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (x y : IDSign.Input)
    (cx : IdentityInput (entryKey c.cpu) (entryHash c.cpu) x)
    (dy : IdentityInput (entryKey d.cpu) (entryHash d.cpu) y)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, c.Execution left trace u ∧ d.Execution right trace v ∧
      Answers c x u ∧ Answers d y v := by
  obtain ⟨u,v,trace,p,q⟩ := c.paired d left right same
  exact ⟨u,v,trace,p,q,answer cx p,answer dy q⟩

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.RecordBuild

def RecordAnswer (c : SailCall base) (x : Input) (d : Fn) (out : Crypto.RISCV64.CPU) : Prop :=
  Writes c.cpu.mem out.mem (c.cpu.reg 12) (out.reg 10) (signRecord x d) ∧
  publish x (expected c.cpu) = report (build x d)

theorem record_answer {c : SailCall base} {x : Input} {env events out}
    (h : ofBytesBE (entryKey c.cpu).toList < Fn.modulus)
    (hashed : entryHash c.cpu = digest x)
    (run : c.Execution env events out) :
    RecordAnswer c x ⟨ofBytesBE (entryKey c.cpu).toList,h⟩ out := by
  have post := run.2.2.1
  have a : Agrees (expected c.cpu) (signRecord x ⟨ofBytesBE (entryKey c.cpu).toList,h⟩) := by
    rw [expected,hashed]
    exact record x _ h
  exact ⟨writes a post.status post.unchanged post.length post.byte,publish_eq _ _ _ a⟩

theorem record_pair (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (x y : Input)
    (hx : ofBytesBE (entryKey c.cpu).toList < Fn.modulus)
    (hy : ofBytesBE (entryKey d.cpu).toList < Fn.modulus)
    (cx : entryHash c.cpu = digest x)
    (dy : entryHash d.cpu = digest y)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, c.Execution left trace u ∧ d.Execution right trace v ∧
      RecordAnswer c x ⟨ofBytesBE (entryKey c.cpu).toList,hx⟩ u ∧
      RecordAnswer d y ⟨ofBytesBE (entryKey d.cpu).toList,hy⟩ v := by
  obtain ⟨u,v,trace,p,q⟩ := c.paired d left right same
  exact ⟨u,v,trace,p,q,record_answer hx cx p,record_answer hy dy q⟩

end Discv5.Imported.Secp256k1Sign.Supplier.RISCV64
