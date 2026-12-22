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

theorem Endpoint.typed {e : Endpoint} (family : e.family = 4 ∨ e.family = 6)
    (port : e.port.toNat < 65536) :
    endpointBytes e.udp (fun _ => 0) = e.canonical := by
  funext k
  rcases family with h | h
  · simp only [udp,h,if_true,endpointBytes,endpointByte,port_word port,canonical,byte,
      true_and,show 16+4 = 20 from rfl]
    split_ifs <;> first | rfl | omega | (rw [getElem!_pos _ _ (by simp; omega)]; simp)
  · simp only [udp,h,show (6 : Word) ≠ 4 by decide,if_false,endpointBytes,endpointByte,
      port_word port,canonical,byte,false_and]
    split_ifs <;> first | rfl | omega | (rw [getElem!_pos _ _ (by simp; omega)]; simp)

end Discv5.OnDatagram
