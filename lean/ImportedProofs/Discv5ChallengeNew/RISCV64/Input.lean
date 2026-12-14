import ImportedProofs.Discv5ChallengeNew.RISCV64.Code
import Models.Discv5NodeFindRISCV64Boundary
import Reference.Discv5ChallengeNew

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine pointer rightPointer)
open Discv5.Bucket.RISCV64 (Placement view)

abbrev scratch (s : Machine) : Word := pointer s
abbrev challenge (s : Machine) : Word := rightPointer s

def rootAddress (s : Machine) : Word := scratch s + 8#64
def root (p : Placement) (s : Machine) : Word := mappedBytes (view p s) (rootAddress s) 8
def clockAddress (s : Machine) : Word := scratch s + 24#64
def senderAddress (s : Machine) : Word := scratch s + 176#64
def endpointAddress (s : Machine) : Word := scratch s + 32#64
def nonceAddress (s : Machine) : Word := scratch s + 152#64
def keyAddress (p : Placement) (s : Machine) : Word := root p s + 112#64
def counterAddress (p : Placement) (s : Machine) : Word := root p s + 144#64
def tableAddress (p : Placement) (s : Machine) : Word := root p s + 2096#64
def sentAddress (s : Machine) : Word := challenge s + 64#64
def clearAddress (s : Machine) : Word := challenge s + 72#64
def nodeAddress (p : Placement) (s : Machine) (i : Nat) : Word :=
  NodeFind.RISCV64.slotAddress (tableAddress p s) i

noncomputable def input (p : Placement) (s : Machine) : Input where
  sender i := (view p s).byteAt (senderAddress s + BitVec.ofNat 64 i.val)
  endpoint i := (view p s).byteAt (endpointAddress s + BitVec.ofNat 64 i.val)
  clock := mappedBytes (view p s) (clockAddress s) 8
  nonce := Vector.ofFn fun i => UInt8.ofBitVec ((view p s).byteAt (nonceAddress s + BitVec.ofNat 64 i.val))
  nodes i := ⟨(view p s).byteAt (nodeAddress p s i + 104#64),
    fun k => (view p s).byteAt (nodeAddress p s i + BitVec.ofNat 64 k)⟩
  sequence i := mappedBytes (view p s) (nodeAddress p s i + 112#64) 8
  randomKey i := (view p s).byteAt (keyAddress p s + BitVec.ofNat 64 i.val)
  randomCounter := mappedBytes (view p s) (counterAddress p s) 8

def functional (p : Placement) (s t : Machine) : Prop :=
  let out := reference (input p s)
  (∀ i : Fin 32, (view p t).byteAt (challenge s + BitVec.ofNat 64 i.val) = out.sender i) ∧
  (∀ i : Fin 32, (view p t).byteAt (challenge s + 32#64 + BitVec.ofNat 64 i.val) = out.endpoint i) ∧
  mappedBytes (view p t) (sentAddress s) 8 = out.sent ∧
  (∀ i < out.clear.length, (view p t).byteAt (clearAddress s + BitVec.ofNat 64 i) = out.clear[i]!) ∧
  mappedBytes (view p t) (counterAddress p s) 8 = out.randomCounter

end Discv5.ChallengeNew.RISCV64
