import ImportedProofs.Secp256k1Sign.DatagramDecision
import Reference.Discv5SendPacket

namespace Discv5.OnDatagram

open private endpointByte from Reference.Discv5SendPacket
open Discv5.SendPacket

def Endpoint.udp (e : Endpoint) : ShellSockaddr.UDPEndpoint :=
  let p := UInt16.ofNat e.port.toNat
  if e.family = 4 then
    .ipv4 ⟨Vector.ofFn fun j : Fin 4 => e.address[j.val]'(by omega),none,some p,none⟩ p
  else
    .ipv6 ⟨e.address,none,some p,none⟩ p

theorem Endpoint.wellFormed (e : Endpoint) : e.udp.wellFormed := by
  unfold udp
  split <;> rfl

theorem Endpoint.port_word {e : Endpoint} (port : e.port.toNat < 65536) :
    (UInt16.ofNat e.port.toNat).toBitVec.zeroExtend 64 = e.port := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt port]
  omega

def Endpoint.destination (e : Endpoint) : Destination :=
  ⟨e.udp,e.port.extractLsb' 16 48⟩

theorem Endpoint.destination_port (e : Endpoint) : e.destination.port = e.port := by
  have low : (UInt16.ofNat e.port.toNat).toBitVec = e.port.extractLsb' 0 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]
  have joined : e.port.extractLsb' 16 48 +++ (UInt16.ofNat e.port.toNat).toBitVec = e.port := by
    rw [low,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
    exact BitVec.extractLsb'_eq_self
  by_cases h : e.family = 4 <;>
    simp only [destination,Destination.port,udp,h,if_true,if_false] <;> exact joined

theorem Endpoint.forwarded {e : Endpoint} (family : e.family = 4 ∨ e.family = 6) :
    endpointBytes e.destination (fun _ => 0) = e.canonical := by
  funext k
  unfold endpointBytes
  rw [e.destination_port]
  change (match e.udp with
    | .ipv4 a _ => endpointByte a.ip 4 e.port (fun _ => 0)
    | .ipv6 a _ => endpointByte a.ip 6 e.port (fun _ => 0)) k = _
  rcases family with h | h
  · simp only [udp,h,if_true,endpointByte,canonical,byte,
      true_and,show 16+4 = 20 from rfl]
    split_ifs <;> first | rfl | omega | (rw [getElem!_pos _ _ (by simp; omega)]; simp)
  · simp only [udp,h,show (6 : Word) ≠ 4 by decide,if_false,endpointByte,
      canonical,byte,false_and]
    split_ifs <;> first | rfl | omega | (rw [getElem!_pos _ _ (by simp; omega)]; simp)

theorem Endpoint.typed {e : Endpoint} (family : e.family = 4 ∨ e.family = 6)
    (port : e.port.toNat < 65536) :
    endpointBytes e.udp (fun _ => 0) = e.canonical := by
  have high : e.port.extractLsb' 16 48 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt port]
    rfl
  have eq : e.destination = (e.udp : Destination) := by rw [destination,high]
  rw [← eq]
  exact forwarded family

end Discv5.OnDatagram
