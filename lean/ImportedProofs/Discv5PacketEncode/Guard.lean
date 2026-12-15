import ImportedProofs.Discv5PacketEncode.Finish

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

/-- Scalar preflight data. Branches do not observe either key, the nonce,
    message bytes, record bytes or old output contents. -/
structure Sizes where
  flag : UInt64
  record : Nat
  message : Nat
  capacity : Nat

def Input.sizes (i : Input) : Sizes := ⟨i.flag,i.record.size,i.message.size,i.capacity⟩

inductive Choice where
  | invalid
  | short
  | write (clear total : Nat)
  deriving DecidableEq

def Choice.status : Choice → BitVec 64
  | .invalid => 6
  | .short => 1
  | .write .. => 0

def Sizes.auth (s : Sizes) : Option Nat :=
  if s.flag = 0 then some 32 else if s.flag = 1 then some 24
  else if s.flag = 2 ∧ s.record ≤ 300 then some (131 + s.record) else none

def Sizes.total (s : Sizes) (header : Nat) : Nat :=
  if s.flag = 1 then header else header + (s.message + 16)

def Sizes.check (s : Sizes) (header : Nat) : Choice :=
  let n := s.total header
  if 1280 < n then .invalid else if s.capacity < 24 then .short
  else if s.capacity - 24 < n then .short else .write header n

def Sizes.choose (s : Sizes) : Choice :=
  match s.auth with
  | none => .invalid
  | some len => s.check (39+len)

variable {i : Input} {a : Authdata}

theorem auth_sizes (ok : authdata i = .ok a) :
    i.sizes.auth = some (authLength a) ∧
    i.sizes.total (39 + authLength a) = totalLength i a := by
  unfold authdata at ok
  split at ok
  · rename_i h
    cases ok
    simp [Sizes.auth,Sizes.total,Input.sizes,h,totalLength,authLength,sealedLength]
  · rename_i h
    split at ok
    · rename_i k
      cases ok
      simp [Sizes.auth,Sizes.total,Input.sizes,k,totalLength,authLength,sealedLength]
    · rename_i k
      split at ok
      · rename_i valid
        cases ok
        simp [Sizes.auth,Sizes.total,Input.sizes,valid.1,valid.2,totalLength,authLength,sealedLength]
      · contradiction

theorem size_bounds {s : Sizes} {n : Nat} (hit : s.auth = some n) :
    24 ≤ n ∧ n ≤ 431 := by
  unfold Sizes.auth at hit
  split at hit
  · cases hit; decide
  · split at hit
    · cases hit; decide
    · split at hit
      · rename_i h
        cases hit
        omega
      · contradiction

/-- The native packet limit check precedes either form of a capacity rejection. -/
def Agrees (i : Input) : Choice → Prop
  | .invalid => prepare i = .error .invalidPacket
  | .short => prepare i = .error .bufferTooSmall
  | .write header total => ∃ a, prepare i = .ok a ∧ header = 39 + authLength a ∧
      total = totalLength i a

theorem choose_agrees (i : Input) : Agrees i i.sizes.choose := by
  cases ok : authdata i with
  | error e =>
    have bad : i.sizes.auth = none ∧ e = .invalidPacket := by
      unfold authdata at ok
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · rename_i f g
          split at ok
          · contradiction
          · rename_i h
            cases ok
            simp [Sizes.auth,Input.sizes,f,g,h]
    rw [Sizes.choose,bad.1]
    rw [bad.2] at ok
    change prepare i = .error .invalidPacket
    unfold prepare
    rw [ok]
    rfl
  | ok a =>
    obtain ⟨size,total⟩ := auth_sizes ok
    simp only [Sizes.choose,size,Sizes.check,total]
    by_cases large : 1280 < totalLength i a
    · rw [if_pos large]
      simp [Agrees,prepare,ok,bind,Except.bind,large]
    rw [if_neg large]
    have cap : i.sizes.capacity = i.capacity := rfl
    rw [cap]
    by_cases small : i.capacity < 24 + totalLength i a
    · have short : (if i.capacity < 24 then Choice.short else
          if i.capacity - 24 < totalLength i a then .short
          else .write (39 + authLength a) (totalLength i a)) = .short := by
        split
        · rfl
        · rw [if_pos (by omega)]
      rw [short]
      simp [Agrees,prepare,ok,bind,Except.bind,large,small,pure,Except.pure]
    rw [if_neg (by omega),if_neg (by omega)]
    exact ⟨a,by simp [prepare,ok,bind,Except.bind,large,small,pure,Except.pure],rfl,rfl⟩

end Discv5.PacketEncode
