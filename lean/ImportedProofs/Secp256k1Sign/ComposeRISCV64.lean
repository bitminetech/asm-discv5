import ImportedProofs.Secp256k1Sign.CopiesRunRISCV64
import ImportedProofs.Secp256k1Sign.HashRunRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Hash.RISCV64 (HashReturn hashReference wrapperStack wrapperFrame)
open Discv5.Imported

structure CopiedPreimage (initial domain challenge ephemeral destination : CPU) (observed : Addr → Prop) : Prop where
  sequence : CopySequence initial domain challenge ephemeral destination
  domainCopy : PayloadWrite (entryState initial) domain observed (frameSP initial + 112) (initial.pc - 368) 27
  challengeCopy : PayloadWrite domain challenge observed (frameSP initial + 112 + 27) (initial.reg 11) 63
  ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP initial + 112 + 90) (initial.reg 12) 33
  destinationCopy : PayloadWrite ephemeral destination observed (frameSP initial + 112 + 123) (initial.reg 13) 32

def hashFrame {linked : LinkLayout} (before after : CPU) (a : Addr) : Prop :=
  let child := hashEntry linked (Edge.digest.prepare before)
  ¬(wrapperStack child).Contains a →
    ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
    ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
    after.mem.read8 a = before.mem.read8 a

theorem hash_child_stack {linked : LinkLayout} {initial domain challenge ephemeral before : CPU}
    (copies : CopySequence initial domain challenge ephemeral before) :
    (hashEntry linked (Edge.digest.prepare before)).reg 2 = frameSP initial := by
  rw [hashEntry]
  exact (Edge.digest.entry_preserves_register linked (linkedAddress linked) before 2
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (copies.destinationStack.trans (copies.ephemeralStack.trans
        (copies.challengeStack.trans (copies.domainStack.trans (entry_effect initial).stack))))

end Discv5.IDSign.RISCV64
