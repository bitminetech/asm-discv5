import Proofs.Discv5DeriveKeysX86_64Unique

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.HMACSHA256.X86_64 (shaAddress sha256Offset)
open Crypto.HKDFSHA256.X86_64 (extract)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

inductive Segment where
  | outer | key | copy | mac | sha
  deriving DecidableEq

def Segment.offset (layout : LinkLayout) : Segment → Val
  | .outer => 0
  | .key => BitVec.ofInt 64 (ecdhOffset layout)
  | .copy => BitVec.ofInt 64 copyOffset
  | .mac => BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset
  | .sha => BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset + BitVec.ofInt 64 sha256Offset

def Segment.size : Segment → Nat
  | .outer => extent
  | .key => 0x23b8
  | .copy => 9
  | .mac => 1057
  | .sha => Crypto.X86_64.codeEnd

def Segment.contains (layout : LinkLayout) (s : Cpu) (pc : Val) (part : Segment) : Prop :=
  (pc - (s.rip + part.offset layout)).toNat < part.size

def Detached (layout : LinkLayout) (s : Cpu) :=
  ∀ part : Segment, ¬ part.contains layout s (returnPC s)

private theorem distance (layout : LinkLayout) (i j : Segment) :
    i = j ∨ i.size ≤ (j.offset layout - i.offset layout).toNat := by
  cases layout <;> cases i <;> cases j <;> decide +kernel

theorem Segment.unique {i j : Segment} {pc : Val}
    (hi : i.contains layout s pc) (hj : j.contains layout s pc) : i = j := by
  by_contra diff
  have l := (distance layout i j).resolve_left diff
  have r := (distance layout j i).resolve_left (Ne.symm diff)
  unfold Segment.contains at hi hj
  have disjoint (x y z : Val) :
      (x - y).toNat ≤ (z - y).toNat ∨ (y - x).toNat ≤ (z - x).toNat := by bv_omega
  have either := disjoint (s.rip + j.offset layout) (s.rip + i.offset layout) pc
  have cancel (x y z : Val) : x + y - (x + z) = y - z := by bv_omega
  rw [cancel, cancel] at either
  omega

inductive Site where
  | outer | key | copy | hash
  deriving DecidableEq

def Segment.site : Segment → Site
  | .outer => .outer
  | .key => .key
  | .copy => .copy
  | .mac | .sha => .hash

def Site.contains (layout : LinkLayout) (s : Cpu) (pc : Val) (tag : Site) : Prop :=
  ∃ part : Segment, part.site = tag ∧ part.contains layout s pc

theorem Site.unique {i j : Site} {pc : Val} (l : i.contains layout s pc) (r : j.contains layout s pc) :
    i = j := by
  obtain ⟨x, rfl, left⟩ := l
  obtain ⟨y, rfl, right⟩ := r
  exact congrArg Segment.site (Segment.unique left right)

end Discv5.DeriveKeys.X86_64
