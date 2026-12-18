import Proofs.Discv5DeriveKeysDisclosure
import Proofs.Discv5DeriveKeysRISCV64Sequence

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure Public (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  link : s.reg 1 = t.reg 1
  pointers : buffers s = buffers t
  disclosure : Disclosure (inputs s) (inputs t)

variable {t : CPU}

theorem Public.frame (p : Public s t) : frameSP s = frameSP t := by
  unfold frameSP
  rw [p.stack]

theorem Public.workspace (p : Public s t) :
    Discv5.DeriveKeys.RISCV64.workspace s = Discv5.DeriveKeys.RISCV64.workspace t := by
  unfold Discv5.DeriveKeys.RISCV64.workspace
  rw [p.frame]

theorem Public.hashBase (p : Public s t) (layout : LinkLayout) :
    hmacBase layout s = hmacBase layout t := by
  unfold hmacBase
  rw [p.pc]

theorem Sequence.publicECDH {l : Resources layout s} {k : Resources layout t}
    (one : Sequence l u) (two : Sequence k v) (p : Public s t) :
    one.ecdhEvents = two.ecdhEvents ∧ ecdhStatus (inputs s) = ecdhStatus (inputs t) := by
  have first := l.opened.dispatch l.geometry layout
  have second := k.opened.dispatch k.geometry layout
  have agree := (first.keys l.geometry).public (second.keys k.geometry) p.disclosure.peer
    (p.disclosure.scalar one.ecdh.derive.1 two.ecdh.derive.1)
    (by rw [first.pc, second.pc, p.pc])
    (by rw [first.stack, second.stack, p.frame])
    (by rw [first.publicKey, second.publicKey, p.pointers])
    (by rw [first.privateKey, second.privateKey, p.pointers])
    (by rw [first.out, second.out, p.workspace])
  exact one.ecdh.public two.ecdh agree

end Discv5.DeriveKeys.RISCV64
