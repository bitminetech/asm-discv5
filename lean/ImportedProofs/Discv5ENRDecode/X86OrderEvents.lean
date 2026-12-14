import ImportedProofs.Discv5ENRDecode.X86TraceOrder
import ImportedProofs.Discv5ENRDecode.X86TracePairs
import ImportedProofs.Discv5ENRDecode.X86LengthBound

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)


open Crypto.X86_64 (Event)

/-- A representative CPU fixes exactly the register operands used for
    address generation. The list comes from the actual decoded block. -/
def blockEvents (base : Val) (b : Block) (regs : Regs) : List Event :=
  parentTrace b.ops {rip := base + BitVec.ofNat 64 b.pc, regs := regs}

def widthEvents (base : Val) (i left right : Nat) : List Event :=
  if i < left then blockEvents base .at353 {} ++ blockEvents base .at368 {}
  else if left < right then blockEvents base .at353 {} ++ blockEvents base .at358 {}
  else (blockEvents base .at353 {} ++ blockEvents base .at358 {}) ++ blockEvents base .at363 {}

def compareEvents (base p q : Val) (i : Nat) (l r : BitVec 8) : List Event :=
  let first := blockEvents base .at377 {rdi := p, rsi := q, rcx := BitVec.ofNat 64 i}
  if l.toNat < r.toNat then first
  else if r.toNat < l.toNat then first ++ blockEvents base .at391 {}
  else (first ++ blockEvents base .at391 {}) ++ blockEvents base .at397 {}

def orderEvents (base p q : Val) (left right : List UInt8) (i : Nat) : List Event :=
  let first := widthEvents base i left.length right.length
  if a : i < left.length then
    if b : i < right.length then
      let both := first ++ compareEvents base p q i left[i].toBitVec right[i].toBitVec
      if left[i] = right[i] then both ++ orderEvents base p q left right (i+1) else both
    else first
  else first
termination_by left.length - i

end Discv5.ENRDecode.X86_64
