import ImportedProofs.Secp256k1Sign.RecordChangeFinalPathRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeLastFrameRISCV64


namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

variable {initial second : Crypto.RISCV64.CPU} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication p base actual s} {b : Publication p base actual u}

open LeanRV64D Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
variable {layout : TranslatedMemory}


variable {live : Address → Prop} {r v : CPU}


structure Delivered (initial r t : CPU) (live : Address → Prop)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (used : Nat) : Prop where
  back : t.pc = initial.pc + 126
  exit : SafeExit initial (skipRestore t)
  kept : Retained live r.mem.read8 (returnedState (skipRestore t)).mem.read8
  post : ∃ bs, wire x req.writes sk = some bs ∧
    Appended (returnedState (skipRestore t)).mem.read8 buffer used bs ∧
    Outcome x req sk key (window initial.mem.read8 (rootPtr initial))
      (window (returnedState (skipRestore t)).mem.read8 (rootPtr initial)) used (some (action used bs))

theorem Issued.deliver {t tr snapshot} {m n : Machine} {c : Copy.RISCV64.Placement} {z : CPU}
    (h : Issued p base actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (one : VirtualState layout s z) (two : VirtualState layout t v)
    (physical : ∀ q, p.physical q = layout.backing q)
    (seen : ∀ q, live q → layout.observed q)
    (off : ∀ q, live q → ¬privatePhysical p s (p.physical q) ∧ ¬outputPhysical p s (p.physical q))
    (prior : Retained live r.mem.read8 z.mem.read8)
    (loan : StackLoan layout c initial m live)
    (save : Saved c initial m n snapshot)
    (start : VirtualState layout n r)
    (gp : v.reg 3 = initial.reg 3) (tp : v.reg 4 = initial.reg 4)
    (count : covers layout.observed (buffer + 16) 8)
    (output : covers layout.observed (buffer + BitVec.ofNat 64 (24 + used)) 328) :
    Delivered initial r v live x req sk key buffer used := by
  obtain ⟨back,_,_,mem⟩ := h.closing done two
  obtain ⟨last,kept⟩ := h.retains done one two physical seen off prior
  have endState := last.returned loan save start gp tp kept
  refine ⟨back,endState,?_,?_⟩
  · rw [endState.memory];exact kept
  · rw [endState.memory,mem]
    obtain ⟨bs,w,append,post⟩ := h.finish done
    have same (q : Address) (vis : layout.observed q) : v.mem.read8 q = (view p t).byteAt q := by
      simp only [view,physical]
      exact (two.ram q vis).symm
    have order : Ordered x := h.data ▸ a.ordered
    have valid : req.Valid := h.request ▸ a.valid
    have size := (signed_record order (Request.valid_writes valid) w).2.2.2.1
    have bound : EmitRecord.length bs.size ≤ 328 := by
      unfold EmitRecord.length EmitRecord.dataOffset
      omega
    refine ⟨bs,w,⟨fun i hi => (same _ (count i hi)).trans (append.1 i hi),
      fun i hi => (same _ (output i (by omega))).trans (append.2 i hi)⟩,post.move ?_⟩
    exact fun i hi => same _ (loan.save.visible i hi)

end Discv5.RecordChange.RISCV64
