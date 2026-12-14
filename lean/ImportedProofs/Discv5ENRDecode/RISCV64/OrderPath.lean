import ImportedProofs.Discv5ENRDecode.RISCV64.OrderBlocks
import ImportedProofs.Discv5ENRDecode.RISCV64.KeyRow

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {u v t : CPU} {p q : Plan} {a b : Addr} {i : Nat} {left right : List UInt8}

def plan268 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 268#64) 2 ++ [.read (frameBase s + 112#64) .double]) ++
    fetchGranules (linkedAddress linked + 270#64) 2⟩

def plan272 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 272#64) 4⟩

def plan276 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 276#64) 4⟩

def plan280 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 280#64) 2⟩

def plan282 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 282#64) 4⟩

def plan286 (linked : LinkedImage) (a b : Addr) (i : Nat) : Plan :=
  ⟨5, fetchGranules (linkedAddress linked + 286#64) 4 ++
    (fetchGranules (linkedAddress linked + 290#64) 4 ++ [.read (a + BitVec.ofNat 64 i) .byte]) ++
    fetchGranules (linkedAddress linked + 294#64) 4 ++
    (fetchGranules (linkedAddress linked + 298#64) 4 ++ [.read (b + BitVec.ofNat 64 i) .byte]) ++
    fetchGranules (linkedAddress linked + 302#64) 4⟩

def plan306 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 306#64) 4⟩

def plan310 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 310#64) 2 ++
    fetchGranules (linkedAddress linked + 312#64) 2⟩

structure Ordered (linked : LinkedImage) (u : CPU) (plan : Plan) (v : CPU) : Prop where
  path : Follows linked u plan v
  image : Resident linked v
  mem : v.mem = u.mem
  kept : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → v.reg r = u.reg r

theorem Ordered.thenPath (x : Ordered linked u p v) (y : Ordered linked v q t) :
    Ordered linked u (p +++ q) t :=
  ⟨x.path.thenPath y.path, y.image, y.mem.trans x.mem, fun r f g h =>
    (y.kept r f g h).trans (x.kept r f g h)⟩

def KeyBytes (u : CPU) (ptr : Addr) (data : List UInt8) : Prop :=
  ∀ j, (h : j < data.length) →
    (Access.read (ptr + BitVec.ofNat 64 j) .byte).permitted u.mem = true ∧
    u.mem.read8 (ptr + BitVec.ofNat 64 j) = data[j].toBitVec

structure OrderInputs (u : CPU) (a b : Addr) (left right : List UInt8) : Prop where
  lhs : KeyBytes u a left
  rhs : KeyBytes u b right
  previous : u.reg 24#5 = a
  current : u.reg 30#5 = b
  priorSize : u.reg 15#5 = BitVec.ofNat 64 left.length
  keySize : u.reg 31#5 = BitVec.ofNat 64 right.length
  bound : left.length ≤ 300 ∧ right.length ≤ 300

theorem OrderInputs.kept (o : OrderInputs u a b left right) (h : Ordered linked u p v) :
    OrderInputs v a b left right :=
  ⟨fun j fit => by rw [h.mem]; exact o.lhs j fit, fun j fit => by rw [h.mem]; exact o.rhs j fit,
    (h.kept 24 (by decide) (by decide) (by decide)).trans o.previous,
    (h.kept 30 (by decide) (by decide) (by decide)).trans o.current,
    (h.kept 15 (by decide) (by decide) (by decide)).trans o.priorSize,
    (h.kept 31 (by decide) (by decide) (by decide)).trans o.keySize, o.bound⟩

theorem step272 (h : Resident linked u) (pc : u.pc = linkedAddress linked + 272#64) :
    Ordered linked u (plan272 linked) (Block.at272.out linked u) := by
  have run := ready272 h pc
  refine ⟨run.follows rfl ?_, run.loaded, (values272 linked u).2, ?_⟩
  · rw [trace272, pc]; rfl
  · exact fun r _ _ _ => kept272 linked u r

theorem step276 (h : Resident linked u) (pc : u.pc = linkedAddress linked + 276#64) :
    Ordered linked u (plan276 linked) (Block.at276.out linked u) := by
  have run := ready276 h pc
  refine ⟨run.follows rfl ?_, run.loaded, (values276 linked u).2, ?_⟩
  · rw [trace276, pc]; rfl
  · exact fun r _ _ _ => kept276 linked u r

theorem step280 (h : Resident linked u) (pc : u.pc = linkedAddress linked + 280#64) :
    Ordered linked u (plan280 linked) (Block.at280.out linked u) := by
  have run := ready280 h pc
  refine ⟨run.follows rfl ?_, run.loaded, (values280 linked u).2, ?_⟩
  · rw [trace280, pc]; rfl
  · exact fun r _ _ _ => kept280 linked u r

theorem step282 (h : Resident linked u) (pc : u.pc = linkedAddress linked + 282#64) :
    Ordered linked u (plan282 linked) (Block.at282.out linked u) := by
  have run := ready282 h pc
  refine ⟨run.follows rfl ?_, run.loaded, (values282 linked u).2, ?_⟩
  · rw [trace282, pc]; rfl
  · exact fun r _ _ _ => kept282 linked u r

theorem step306 (h : Resident linked u) (pc : u.pc = linkedAddress linked + 306#64) :
    Ordered linked u (plan306 linked) (Block.at306.out linked u) := by
  have run := ready306 h pc
  refine ⟨run.follows rfl ?_, run.loaded, (values306 linked u).2, ?_⟩
  · rw [trace306, pc]; rfl
  · exact fun r _ _ _ => kept306 linked u r

theorem step310 (h : Resident linked u) (pc : u.pc = linkedAddress linked + 310#64) :
    Ordered linked u (plan310 linked) (Block.at310.out linked u) := by
  have run := ready310 h pc
  refine ⟨run.follows rfl ?_, run.loaded, (values310 linked u).2.1, ?_⟩
  · rw [trace310, pc]; simp [plan310, BitVec.add_assoc]
  · exact fun r x _ _ => kept310 linked u r x

end Discv5.ENRDecode.RISCV64
