import ImportedProofs.Discv5ChallengeNew.X86_64.Code
import Models.Discv5NodeFindX86_64
import Reference.Discv5ChallengeNew

namespace Discv5.ChallengeNew.X86_64

open X86

def scratch (s : Cpu) : Val := s.regs.rdi
def challenge (s : Cpu) : Val := s.regs.rsi
def rootAddress (s : Cpu) : Val := scratch s + 8#64
def root (s : Cpu) : Val := s.mem.readSize .q (rootAddress s)
def clockAddress (s : Cpu) : Val := scratch s + 24#64
def senderAddress (s : Cpu) : Val := scratch s + 176#64
def endpointAddress (s : Cpu) : Val := scratch s + 32#64
def nonceAddress (s : Cpu) : Val := scratch s + 152#64
def keyAddress (s : Cpu) : Val := root s + 112#64
def counterAddress (s : Cpu) : Val := root s + 144#64
def tableAddress (s : Cpu) : Val := root s + 2096#64
def sentAddress (s : Cpu) : Val := challenge s + 64#64
def clearAddress (s : Cpu) : Val := challenge s + 72#64

def nodeAddress (s : Cpu) (i : Nat) : Val :=
  NodeFind.X86_64.slotAddress (tableAddress s) i

def input (s : Cpu) : Input where
  sender i := s.mem.read (senderAddress s + BitVec.ofNat 64 i.val)
  endpoint i := s.mem.read (endpointAddress s + BitVec.ofNat 64 i.val)
  clock := s.mem.readSize .q (clockAddress s)
  nonce := Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read (nonceAddress s + BitVec.ofNat 64 i.val))
  nodes i := ⟨s.mem.read (nodeAddress s i + 104#64),
    fun k => s.mem.read (nodeAddress s i + BitVec.ofNat 64 k)⟩
  sequence i := s.mem.readSize .q (nodeAddress s i + 112#64)
  randomKey i := s.mem.read (keyAddress s + BitVec.ofNat 64 i.val)
  randomCounter := s.mem.readSize .q (counterAddress s)

def functional (s t : Cpu) : Prop :=
  let out := reference (input s)
  (∀ i : Fin 32, t.mem.read (challenge s + BitVec.ofNat 64 i.val) = out.sender i) ∧
  (∀ i : Fin 32, t.mem.read (challenge s + 32#64 + BitVec.ofNat 64 i.val) = out.endpoint i) ∧
  t.mem.readSize .q (sentAddress s) = out.sent ∧
  (∀ i < out.clear.length, t.mem.read (clearAddress s + BitVec.ofNat 64 i) = out.clear[i]!) ∧
  t.mem.readSize .q (counterAddress s) = out.randomCounter

end Discv5.ChallengeNew.X86_64
