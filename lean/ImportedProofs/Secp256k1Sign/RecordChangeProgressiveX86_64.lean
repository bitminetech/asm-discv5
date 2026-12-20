import ImportedProofs.Secp256k1Sign.RecordChangeLoadedX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.X86_64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop} {g : EmitRecord.X86_64.Grants}

open Discv5.Copy.X86_64 (Observation)
open Discv5.EmitRecord.X86_64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)
variable {c : Copy.X86_64.Grants}

variable {other : Vector UInt8 32} {k : Copy.X86_64.Grants}


variable {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}

def Loaded (p : Ticket l base c g s x req sk key live keep buffer actual capacity used) (q : Cpu) (_ : Block) :=
  Installed p.provision.exec s.rip q

theorem Updated.failed {snapshot tr}
    (assets : SetterAssets c s x req sk live keep)
    (h : Updated c s t w x sk snapshot req tr)
    (bad : full x req.writes = true) :
    Recovery.Failed s (afterSetter req.endpoint w) x req sk := by
  cases h with
  | @entry e tr run _ =>
    change Recovery.EntryFallback c s x e sk live keep at assets
    exact (assets.establish run bad).1
  | @endpoint req tr kind run _ =>
    have loan : Recovery.EndpointFallback c s x req sk live keep := by
      cases req <;> first | exact assets | contradiction
    rw [kind]
    exact (loan.establish run bad).1

theorem Ticket.adjusted (p : Ticket l base c g s x req sk key live keep buffer actual capacity used) (up : Bool)
    (h : Installed p.provision.exec s.rip u)
    (pos : Positioned (addresses s) u (if up then .increment else .decrement)) :
    Installed p.provision.exec s.rip (step (adjust up) u) := by
  have ptr : u.regs.rbp = rootPtr s := by
    cases up <;> exact pos.inputs
  have off : ∀ q, keep q → 8 ≤ (q - (u.regs.rbp + 104)).toNat := by
    rw [ptr];exact p.fallback.off
  exact h.retained (adjust_retains up u pos.access off)
    (fun j hj => p.fallback.retained _ (p.provision.text j hj))

theorem Ticket.sign_loaded (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (h : Installed p.provision.exec s.rip u) (back : Installed p.provision.exec s.rip v)
    (pos : ∀ b ∈ signingBlocks, Positioned (addresses s) (signs u v b) b) :
    ∀ b ∈ signingBlocks, Loaded p (signs u v b) b := by
  have counted := p.adjusted true h (pos .increment (by simp [signingBlocks]))
  intro b hb
  simp [signingBlocks] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact h
  · exact counted
  · apply counted.same
    change (step (move .rdi .rbp) (step (adjust true) u)).mem = _
    have live : (step (adjust true) u).ms = none := (pos .build (by simp [signingBlocks])).access
    rw [move_effect _ .rdi .rbp live]
  · exact back

theorem Ticket.checked_loaded (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (h : Installed p.provision.exec s.rip v) (pos : Positioned (addresses s) v .status) : Installed p.provision.exec s.rip (checked v) := by
  apply h.same
  exact (status_effect v true s.rip pos.access pos.pc p.provision.assets.failPC).2.2.2.1

theorem Ticket.restore_loaded (p : Ticket l base c g s x req sk key live keep buffer actual capacity used) {tr}
    (text : covers p.provision.backup s.rip bytes.length)
    (h : Installed p.provision.exec s.rip u) (bad : Recovery.Failed s u x req sk)
    {cg : Copy.X86_64.Grants} (grant : Recovery.Grant cg s.rip u) (run : Recovery.Restored s.rip u v tr) :
    (∀ b ∈ rollbackBlocks, Loaded p (rollbackState u b) b) ∧ Installed p.provision.exec s.rip v := by
  constructor
  · intro b hb
    simp [rollbackBlocks] at hb
    rcases hb with rfl | rfl
    · exact h
    · exact h.same (restore_args u bad.running).2.2.2.1
  · have kept := (Recovery.Restored.retains bad grant run p.provision.fullLoan.off p.provision.fullLoan.push).2
    exact h.retained kept text

end Discv5.RecordChange.X86_64
