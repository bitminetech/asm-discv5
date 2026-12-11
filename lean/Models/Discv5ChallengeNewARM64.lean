import Arm64.Trusted.ISA.Semantics
import Models.Discv5ChallengeNewImage
import Models.Discv5NodeFindARM64
import Reference.Discv5ChallengeNew

namespace Discv5.ChallengeNew.ARM64

open Arm64

abbrev Word := BitVec 64

def program (pc : Word) : Program :=
  Program.ofWords pc Image.arm64 [] noSyscalls

def scratch (s : State) : Word := s.readReg64 .x0
def challenge (s : State) : Word := s.readReg64 .x1
def rootAddress (s : State) : Word := scratch s + 8#64
def root (s : State) : Word := s.mem.read64 (rootAddress s)
def clockAddress (s : State) : Word := scratch s + 24#64
def senderAddress (s : State) : Word := scratch s + 176#64
def endpointAddress (s : State) : Word := scratch s + 32#64
def nonceAddress (s : State) : Word := scratch s + 152#64
def keyAddress (s : State) : Word := root s + 112#64
def counterAddress (s : State) : Word := root s + 144#64
def tableAddress (s : State) : Word := root s + 2096#64

def sentAddress (s : State) : Word := challenge s + 64#64
def clearAddress (s : State) : Word := challenge s + 72#64

def copyBase (pc : Word) : Word := pc - 0x26a0#64
def randomBase (pc : Word) : Word := pc - 0x23d0#64
def nodeFindBase (pc : Word) : Word := pc - 0x7c0#64
def storeBase (pc : Word) : Word := pc - 0x25b0#64
def protocolAddress (pc : Word) : Word := pc - 0x15f0#64


def nodeAddress (s : State) (idx : Nat) : Word :=
  tableAddress s + BitVec.ofNat 64 (idx * NodeFind.slotSize)

def input (s : State) : Input where
  sender i := s.mem.read8 (senderAddress s + BitVec.ofNat 64 i.val)
  endpoint i := s.mem.read8 (endpointAddress s + BitVec.ofNat 64 i.val)
  clock := s.mem.read64 (clockAddress s)
  nonce := Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (nonceAddress s + BitVec.ofNat 64 i.val))
  nodes i := NodeFind.ARM64.readSlot s.mem (nodeAddress s i)
  sequence i := s.mem.read64 (nodeAddress s i + 112#64)
  randomKey i := s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val)
  randomCounter := s.mem.read64 (counterAddress s)

def Functional (s t : State) : Prop :=
  let out := reference (input s)
  (∀ i : Fin 32, t.mem.read8 (challenge s + BitVec.ofNat 64 i.val) = out.sender i) ∧
  (∀ i : Fin 32, t.mem.read8 (challenge s + 32#64 + BitVec.ofNat 64 i.val) = out.endpoint i) ∧
  t.mem.read64 (sentAddress s) = out.sent ∧
  (∀ i < out.clear.length, t.mem.read8 (clearAddress s + BitVec.ofNat 64 i) = out.clear[i]!) ∧
  t.mem.read64 (counterAddress s) = out.randomCounter

end Discv5.ChallengeNew.ARM64
